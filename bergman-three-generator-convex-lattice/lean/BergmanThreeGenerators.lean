import Mathlib

/-! Bergman, "On lattices of convex sets in R^n" (math/0409288), end of Section 12:
a 3-generator sublattice of RelConv(S), S ⊂ ℝ⁴, with an infinite ascending chain, an infinite
descending chain and an infinite antichain. AI-assisted proof (Claude). -/

section part_BL1

/-!
# Bergman's 3-generator question: core definitions

`E = (ℝ × ℝ) × (ℝ × ℝ)` is ℝ⁴ written as `V1 × V2`.
-/

namespace Bergman

abbrev E := (ℝ × ℝ) × (ℝ × ℝ)

/-- Directions of the three snowflake segments (a linear image of a regular hexagon:
`P 1 = P 0 + P 2`). -/
def P : Fin 3 → E := ![((1, 0), (0, 0)), ((1, 1), (0, 0)), ((0, 1), (0, 0))]

/-- Directions of Bergman's four rays `q1..q4 = (0,3),(1,2),(2,1),(3,0)` in `V2`. -/
def Q : Fin 4 → E := ![((0, 0), (0, 3)), ((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 0), (3, 0))]

/-- `Seg c d` = union of the segments `[-c_i P_i, c_i P_i]` and `[0, d_j Q_j]`. -/
def Seg (c : Fin 3 → ℝ) (d : Fin 4 → ℝ) : Set E :=
  {x | (∃ i t, |t| ≤ c i ∧ x = t • P i) ∨ (∃ j t, 0 ≤ t ∧ t ≤ d j ∧ x = t • Q j)}

def φ1 (w : ℝ × ℝ) (x : E) : ℝ := w.1 * x.1.1 + w.2 * x.1.2
def φ2 (w : ℝ × ℝ) (x : E) : ℝ := w.1 * x.2.1 + w.2 * x.2.2

lemma PP {i k : Fin 3} {t s : ℝ} (h : t • P i = s • P k) :
    (i = k ∧ t = s) ∨ (t = 0 ∧ s = 0) := by
  fin_cases i <;> fin_cases k <;> simp [P, Prod.ext_iff] at h ⊢ <;>
    (try obtain ⟨h1, h2⟩ := h) <;> (try obtain ⟨h1, h2⟩ := h1) <;>
    first | linarith | (constructor <;> linarith) | skip

lemma PQ {i : Fin 3} {j : Fin 4} {t s : ℝ} (h : t • P i = s • Q j) : t = 0 ∧ s = 0 := by
  fin_cases i <;> fin_cases j <;> simp [P, Q, Prod.ext_iff] at h ⊢ <;> (try constructor) <;> linarith

lemma QQ {j k : Fin 4} {t s : ℝ} (h : t • Q j = s • Q k) :
    (j = k ∧ t = s) ∨ (t = 0 ∧ s = 0) := by
  fin_cases j <;> fin_cases k <;> simp [Q, Prod.ext_iff] at h ⊢
  all_goals (try obtain ⟨h1, h2⟩ := h)
  all_goals first | linarith | (constructor <;> linarith)

end Bergman

end part_BL1

section part_BL2

namespace Bergman

lemma memP {c : Fin 3 → ℝ} {d : Fin 4 → ℝ} {i : Fin 3} {s : ℝ} (hs : 0 < s) :
    s • P i ∈ Seg c d ↔ s ≤ c i := by
  constructor
  · rintro (⟨k, t, ht, hx⟩ | ⟨j, t, _, _, hx⟩)
    · rcases PP hx with ⟨rfl, rfl⟩ | ⟨h1, _⟩
      · exact (le_abs_self _).trans ht
      · linarith
    · linarith [(PQ hx).1]
  · intro h; exact Or.inl ⟨i, s, by rw [abs_of_pos hs]; exact h, rfl⟩

lemma memQ {c : Fin 3 → ℝ} {d : Fin 4 → ℝ} {j : Fin 4} {s : ℝ} (hs : 0 < s) :
    s • Q j ∈ Seg c d ↔ s ≤ d j := by
  constructor
  · rintro (⟨k, t, _, hx⟩ | ⟨k, t, _, ht, hx⟩)
    · linarith [(PQ hx.symm).2]
    · rcases QQ hx with ⟨rfl, rfl⟩ | ⟨h1, _⟩
      · exact ht
      · linarith
  · intro h; exact Or.inr ⟨j, s, hs.le, h, rfl⟩

lemma zero_mem {c : Fin 3 → ℝ} {d : Fin 4 → ℝ} (hc : ∀ i, 0 ≤ c i) : (0 : E) ∈ Seg c d :=
  Or.inl ⟨0, 0, by simpa using hc 0, by simp⟩

lemma Seg_mono {c c' : Fin 3 → ℝ} {d d' : Fin 4 → ℝ} (hc : ∀ i, c i ≤ c' i)
    (hd : ∀ j, d j ≤ d' j) : Seg c d ⊆ Seg c' d' := by
  rintro x (⟨i, t, ht, rfl⟩ | ⟨j, t, h0, ht, rfl⟩)
  · exact Or.inl ⟨i, t, ht.trans (hc i), rfl⟩
  · exact Or.inr ⟨j, t, h0, ht.trans (hd j), rfl⟩

lemma Seg_subset_iff {c c' : Fin 3 → ℝ} {d d' : Fin 4 → ℝ} (hc' : ∀ i, 0 ≤ c' i)
    (hd' : ∀ j, 0 ≤ d' j) :
    Seg c d ⊆ Seg c' d' ↔ (∀ i, c i ≤ c' i) ∧ ∀ j, d j ≤ d' j := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · by_cases hci : 0 < c i
      · exact (memP hci).1 (h ((memP hci).2 le_rfl))
      · linarith [hc' i]
    · by_cases hdj : 0 < d j
      · exact (memQ hdj).1 (h ((memQ hdj).2 le_rfl))
      · linarith [hd' j]
  · rintro ⟨h1, h2⟩; exact Seg_mono h1 h2

lemma Seg_union {c c' c'' : Fin 3 → ℝ} {d d' d'' : Fin 4 → ℝ}
    (hc : ∀ i, c'' i = max (c i) (c' i)) (hd : ∀ j, d'' j = max (d j) (d' j)) :
    Seg c d ∪ Seg c' d' = Seg c'' d'' := by
  ext x; constructor
  · rintro (h | h)
    · exact Seg_mono (fun i => by rw [hc]; exact le_max_left _ _)
        (fun j => by rw [hd]; exact le_max_left _ _) h
    · exact Seg_mono (fun i => by rw [hc]; exact le_max_right _ _)
        (fun j => by rw [hd]; exact le_max_right _ _) h
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, h0, ht, rfl⟩)
    · rw [hc] at ht
      rcases le_max_iff.1 ht with h | h
      · exact Or.inl (Or.inl ⟨i, t, h, rfl⟩)
      · exact Or.inr (Or.inl ⟨i, t, h, rfl⟩)
    · rw [hd] at ht
      rcases le_max_iff.1 ht with h | h
      · exact Or.inl (Or.inr ⟨j, t, h0, h, rfl⟩)
      · exact Or.inr (Or.inr ⟨j, t, h0, h, rfl⟩)

lemma Seg_inter {c c' c'' : Fin 3 → ℝ} {d d' d'' : Fin 4 → ℝ}
    (hc : ∀ i, c'' i = min (c i) (c' i)) (hd : ∀ j, d'' j = min (d j) (d' j))
    (h0 : ∀ i, 0 ≤ c'' i) :
    Seg c d ∩ Seg c' d' = Seg c'' d'' := by
  ext x; constructor
  · rintro ⟨h, h'⟩
    have z : (0 : E) ∈ Seg c'' d'' := zero_mem h0
    rcases h with ⟨i, t, ht, rfl⟩ | ⟨j, t, h0', ht, rfl⟩ <;>
      rcases h' with ⟨k, s, hs, hx⟩ | ⟨l, s, h0s, hs, hx⟩
    · rcases PP hx with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · exact Or.inl ⟨i, t, by rw [hc]; exact le_min ht hs, rfl⟩
      · simpa using z
    · rw [(PQ hx).1]; simpa using z
    · rw [(PQ hx.symm).2]; simpa using z
    · rcases QQ hx with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · exact Or.inr ⟨j, t, h0', by rw [hd]; exact le_min ht hs, rfl⟩
      · simpa using z
  · intro h
    exact ⟨Seg_mono (fun i => by rw [hc]; exact min_le_left _ _)
        (fun j => by rw [hd]; exact min_le_left _ _) h,
      Seg_mono (fun i => by rw [hc]; exact min_le_right _ _)
        (fun j => by rw [hd]; exact min_le_right _ _) h⟩

lemma φ1_combo (w : ℝ × ℝ) (x y : E) (a b : ℝ) :
    φ1 w (a • x + b • y) = a * φ1 w x + b * φ1 w y := by simp [φ1]; ring
lemma φ2_combo (w : ℝ × ℝ) (x y : E) (a b : ℝ) :
    φ2 w (a • x + b • y) = a * φ2 w x + b * φ2 w y := by simp [φ2]; ring
lemma φ1_smul (w : ℝ × ℝ) (x : E) (t : ℝ) : φ1 w (t • x) = t * φ1 w x := by simp [φ1]; ring
lemma φ2_smul (w : ℝ × ℝ) (x : E) (t : ℝ) : φ2 w (t • x) = t * φ2 w x := by simp [φ2]; ring
lemma φ1_Q (w : ℝ × ℝ) (j : Fin 4) : φ1 w (Q j) = 0 := by fin_cases j <;> simp [φ1, Q]
lemma φ2_P (w : ℝ × ℝ) (i : Fin 3) : φ2 w (P i) = 0 := by fin_cases i <;> simp [φ2, P]

/-- Upper bound for a functional on `V1`, via convexity. -/
lemma UB1 {c : Fin 3 → ℝ} {d : Fin 4 → ℝ} (w : ℝ × ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ i, c i * |φ1 w (P i)| ≤ β) : ∀ x ∈ convexHull ℝ (Seg c d), |φ1 w x| ≤ β := by
  have hconv : Convex ℝ {x : E | |φ1 w x| ≤ β} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at *
    rw [φ1_combo]
    calc |a * φ1 w x + b * φ1 w y| ≤ |a * φ1 w x| + |b * φ1 w y| := abs_add_le _ _
      _ = a * |φ1 w x| + b * |φ1 w y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * β + b * β := by gcongr
      _ = β := by rw [← add_mul, hab, one_mul]
  have hsub : Seg c d ⊆ {x : E | |φ1 w x| ≤ β} := by
    rintro x (⟨i, t, ht, rfl⟩ | ⟨j, t, _, _, rfl⟩)
    · simp only [Set.mem_ofPred_eq, φ1_smul, abs_mul]
      calc |t| * |φ1 w (P i)| ≤ c i * |φ1 w (P i)| := by gcongr
        _ ≤ β := h i
    · simp [φ1_smul, φ1_Q, hβ]
  exact fun x hx => convexHull_min hsub hconv hx

/-- Upper bound for a functional on `V2`, via convexity. -/
lemma UB2 {c : Fin 3 → ℝ} {d : Fin 4 → ℝ} (w : ℝ × ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ j, d j * φ2 w (Q j) ≤ β) : ∀ x ∈ convexHull ℝ (Seg c d), φ2 w x ≤ β := by
  have hconv : Convex ℝ {x : E | φ2 w x ≤ β} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at *
    rw [φ2_combo]
    nlinarith
  have hsub : Seg c d ⊆ {x : E | φ2 w x ≤ β} := by
    rintro x (⟨i, t, ht, rfl⟩ | ⟨j, t, h0, ht, rfl⟩)
    · simp [φ2_smul, φ2_P, hβ]
    · simp only [Set.mem_ofPred_eq, φ2_smul]
      have := h j
      rcases le_total 0 (φ2 w (Q j)) with hq | hq
      · nlinarith
      · nlinarith
  exact fun x hx => convexHull_min hsub hconv hx

/-- What it takes for the snowflake part `c` to close up to `c'`. -/
def Cl1 (c c' : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ c' i ∧ c' i ≤ 1) ∧
  (∀ i, c' i • P i ∈ convexHull ℝ (Seg c ![0, 0, 0, 0]) ∧
        (-c' i) • P i ∈ convexHull ℝ (Seg c ![0, 0, 0, 0])) ∧
  (∀ i, ∃ w : ℝ × ℝ, ∃ β, 0 ≤ β ∧ (∀ k, c k * |φ1 w (P k)| ≤ β) ∧ 0 < |φ1 w (P i)| ∧
        β ≤ c' i * |φ1 w (P i)|)

/-- What it takes for the ray part `d` to close up to `d'`. -/
def Cl2 (d d' : Fin 4 → ℝ) : Prop :=
  (∀ j, 0 ≤ d' j ∧ d' j ≤ 1) ∧
  (∀ j, d' j • Q j ∈ convexHull ℝ (Seg ![0, 0, 0] d)) ∧
  (∀ j, ∃ w : ℝ × ℝ, ∃ β, 0 ≤ β ∧ (∀ k, d k * φ2 w (Q k) ≤ β) ∧ 0 < φ2 w (Q j) ∧
        β ≤ d' j * φ2 w (Q j))

/-- The ambient set: three full snowflake segments and four rays. -/
def S : Set E := Seg 1 1

theorem closure_eq {c c' : Fin 3 → ℝ} {d d' : Fin 4 → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hd : ∀ j, 0 ≤ d j) (h1 : Cl1 c c') (h2 : Cl2 d d') :
    convexHull ℝ (Seg c d) ∩ S = Seg c' d' := by
  obtain ⟨b1, m1, u1⟩ := h1
  obtain ⟨b2, m2, u2⟩ := h2
  have hz : ∀ i, (0 : ℝ) ≤ (![0, 0, 0, 0] : Fin 4 → ℝ) i := by intro i; fin_cases i <;> simp
  have hz3 : ∀ i, (0 : ℝ) ≤ (![0, 0, 0] : Fin 3 → ℝ) i := by intro i; fin_cases i <;> simp
  have sub1 : convexHull ℝ (Seg c ![0, 0, 0, 0]) ⊆ convexHull ℝ (Seg c d) :=
    convexHull_mono (Seg_mono (fun i => le_rfl) (fun j => by fin_cases j <;> simp [hd]))
  have sub2 : convexHull ℝ (Seg ![0, 0, 0] d) ⊆ convexHull ℝ (Seg c d) :=
    convexHull_mono (Seg_mono (fun i => by fin_cases i <;> simp [hc]) (fun j => le_rfl))
  have zH : (0 : E) ∈ convexHull ℝ (Seg c d) := subset_convexHull ℝ _ (zero_mem hc)
  ext x; constructor
  · rintro ⟨hx, (⟨i, t, ht, rfl⟩ | ⟨j, t, h0, ht, rfl⟩)⟩
    · obtain ⟨w, β, hβ, hk, hpos, hle⟩ := u1 i
      have := UB1 w hβ hk _ hx
      rw [φ1_smul, abs_mul] at this
      refine Or.inl ⟨i, t, ?_, rfl⟩
      exact le_of_mul_le_mul_right (this.trans hle) hpos
    · obtain ⟨w, β, hβ, hk, hpos, hle⟩ := u2 j
      have := UB2 w hβ hk _ hx
      rw [φ2_smul] at this
      refine Or.inr ⟨j, t, h0, ?_, rfl⟩
      exact le_of_mul_le_mul_right (this.trans hle) hpos
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, h0, ht, rfl⟩)
    · refine ⟨?_, Or.inl ⟨i, t, ht.trans (b1 i).2, rfl⟩⟩
      rcases eq_or_lt_of_le (b1 i).1 with h | h
      · have : t = 0 := abs_nonpos_iff.1 (by rw [← h] at ht; exact ht)
        simp [this, zH]
      · rcases le_total 0 t with htp | htn
        · have := (convex_convexHull ℝ (Seg c d)).smul_mem_of_zero_mem zH (sub1 (m1 i).1)
            ⟨div_nonneg htp h.le, (div_le_one h).2 ((le_abs_self t).trans ht)⟩
          rwa [smul_smul, div_mul_cancel₀ _ h.ne'] at this
        · have := (convex_convexHull ℝ (Seg c d)).smul_mem_of_zero_mem zH (sub1 (m1 i).2)
            ⟨div_nonneg (neg_nonneg.2 htn) h.le,
              (div_le_one h).2 ((neg_le_abs t).trans ht)⟩
          rwa [smul_smul, div_mul_eq_mul_div, neg_mul_neg, mul_div_assoc,
            div_self h.ne', mul_one] at this
    · refine ⟨?_, Or.inr ⟨j, t, h0, ht.trans (b2 j).2, rfl⟩⟩
      rcases eq_or_lt_of_le (b2 j).1 with h | h
      · have : t = 0 := le_antisymm (by rw [← h] at ht; exact ht) h0
        simp [this, zH]
      · have := (convex_convexHull ℝ (Seg c d)).smul_mem_of_zero_mem zH (sub2 (m2 j))
          ⟨div_nonneg h0 h.le, (div_le_one h).2 ht⟩
        rwa [smul_smul, div_mul_cancel₀ _ h.ne'] at this

end Bergman

end part_BL2

section part_BL3

namespace Bergman

lemma segP {c : Fin 3 → ℝ} {d : Fin 4 → ℝ} (i : Fin 3) {t : ℝ} (h : |t| ≤ c i) :
    t • P i ∈ convexHull ℝ (Seg c d) := subset_convexHull ℝ _ (Or.inl ⟨i, t, h, rfl⟩)

lemma segQ {c : Fin 3 → ℝ} {d : Fin 4 → ℝ} (j : Fin 4) {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ d j) :
    t • Q j ∈ convexHull ℝ (Seg c d) := subset_convexHull ℝ _ (Or.inr ⟨j, t, h0, h, rfl⟩)

lemma combo {s : Set E} {x y z : E} (hx : x ∈ convexHull ℝ s) (hy : y ∈ convexHull ℝ s)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hz : z = a • x + b • y) :
    z ∈ convexHull ℝ s := hz ▸ convex_convexHull ℝ s hx hy ha hb hab

/-- closes certificate side goals -/
macro "ktac" : tactic => `(tactic| ((try intro k) <;> (try fin_cases k) <;>
  simp [φ1, φ2, P, Q, abs_of_nonneg, abs_of_pos] <;> (try norm_num) <;>
  (try (first | positivity | assumption | linarith | nlinarith))))

/-! ### Snowflake closures -/

lemma cl1_single0 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Cl1 ![s, 0, 0] ![s, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [h0, h1]
  · intro i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, neg_zero]
    all_goals first
      | exact ⟨segP 0 (by simp [abs_of_nonneg h0]), segP 0 (by simp [abs_of_nonneg h0])⟩
      | exact ⟨segP _ (by simp), segP _ (by simp)⟩
  · intro i; fin_cases i
    · exact ⟨(1, 0), s, h0, by ktac, by ktac, by ktac⟩
    · exact ⟨(0, 1), 0, le_rfl, by ktac, by ktac, by ktac⟩
    · exact ⟨(0, 1), 0, le_rfl, by ktac, by ktac, by ktac⟩

lemma cl1_single2 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Cl1 ![0, 0, s] ![0, 0, s] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [h0, h1]
  · intro i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, neg_zero]
    all_goals first
      | exact ⟨segP 2 (by simp [abs_of_nonneg h0]), segP 2 (by simp [abs_of_nonneg h0])⟩
      | exact ⟨segP _ (by simp), segP _ (by simp)⟩
  · intro i; fin_cases i
    · exact ⟨(1, 0), 0, le_rfl, by ktac, by ktac, by ktac⟩
    · exact ⟨(1, 0), 0, le_rfl, by ktac, by ktac, by ktac⟩
    · exact ⟨(0, 1), s, h0, by ktac, by ktac, by ktac⟩

macro "vtac" : tactic => `(tactic| (ext <;> simp [P, Q] <;> (try field_simp) <;> (try ring_nf) <;> (try linarith)))

macro "msimp" : tactic => `(tactic| simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, neg_zero])

lemma cl1_pair12 {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : Cl1 ![0, s, s] ![s / 2, s, s] := by
  have a1 : |s| ≤ s := by rw [abs_of_pos h0]
  have a2 : |-s| ≤ s := by rw [abs_neg, abs_of_pos h0]
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> constructor <;> linarith
  · intro i; fin_cases i <;> msimp
    · exact ⟨combo (segP 1 a1) (segP 2 a2) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
        (by vtac), combo (segP 1 a2) (segP 2 a1) (1/2) (1/2) (by norm_num) (by norm_num)
        (by norm_num) (by vtac)⟩
    · exact ⟨segP 1 a1, segP 1 a2⟩
    · exact ⟨segP 2 a1, segP 2 a2⟩
  · intro i; fin_cases i
    · exact ⟨(2, -1), s, h0.le, by ktac, by ktac, by ktac⟩
    · exact ⟨(0, 1), s, h0.le, by ktac, by ktac, by ktac⟩
    · exact ⟨(0, 1), s, h0.le, by ktac, by ktac, by ktac⟩

lemma cl1_pair02 {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : Cl1 ![s, 0, s] ![s, s / 2, s] := by
  have a1 : |s| ≤ s := by rw [abs_of_pos h0]
  have a2 : |-s| ≤ s := by rw [abs_neg, abs_of_pos h0]
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> constructor <;> linarith
  · intro i; fin_cases i <;> msimp
    · exact ⟨segP 0 a1, segP 0 a2⟩
    · exact ⟨combo (segP 0 a1) (segP 2 a1) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
        (by vtac), combo (segP 0 a2) (segP 2 a2) (1/2) (1/2) (by norm_num) (by norm_num)
        (by norm_num) (by vtac)⟩
    · exact ⟨segP 2 a1, segP 2 a2⟩
  · intro i; fin_cases i
    · exact ⟨(1, 0), s, h0.le, by ktac, by ktac, by ktac⟩
    · exact ⟨(1, 1), s, h0.le, by ktac, by ktac, by ktac⟩
    · exact ⟨(0, 1), s, h0.le, by ktac, by ktac, by ktac⟩

lemma cl1_pair01 {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : Cl1 ![s, s, 0] ![s, s, s / 2] := by
  have a1 : |s| ≤ s := by rw [abs_of_pos h0]
  have a2 : |-s| ≤ s := by rw [abs_neg, abs_of_pos h0]
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> constructor <;> linarith
  · intro i; fin_cases i <;> msimp
    · exact ⟨segP 0 a1, segP 0 a2⟩
    · exact ⟨segP 1 a1, segP 1 a2⟩
    · exact ⟨combo (segP 1 a1) (segP 0 a2) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
        (by vtac), combo (segP 1 a2) (segP 0 a1) (1/2) (1/2) (by norm_num) (by norm_num)
        (by norm_num) (by vtac)⟩
  · intro i; fin_cases i
    · exact ⟨(1, 0), s, h0.le, by ktac, by ktac, by ktac⟩
    · exact ⟨(1, 0), s, h0.le, by ktac, by ktac, by ktac⟩
    · exact ⟨(-1, 2), s, h0.le, by ktac, by ktac, by ktac⟩

/-! ### Ray closures -/

lemma cl2_closed {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    Cl2 ![0, a, b, 0] ![0, a, b, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [a0, a1, b0, b1]
  · intro j; fin_cases j <;> msimp
    · exact segQ 0 le_rfl (by simp)
    · exact segQ 1 a0 (by simp)
    · exact segQ 2 b0 (by simp)
    · exact segQ 3 le_rfl (by simp)
  · intro j; fin_cases j
    · exact ⟨(-3, 1), 0, le_rfl, by ktac, by ktac, by ktac⟩
    · exact ⟨(-1, 2), 3 * a, by positivity, by ktac, by ktac, by ktac⟩
    · exact ⟨(2, -1), 3 * b, by positivity, by ktac, by ktac, by ktac⟩
    · exact ⟨(1, -3), 0, le_rfl, by ktac, by ktac, by ktac⟩

lemma cl2_odd {a b b' : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (hb : b ≤ b')
    (hb' : b' * (a + 1) = 2 * a) : Cl2 ![0, a, b, 1] ![0, a, b', 1] := by
  have b'0 : 0 ≤ b' := b0.trans hb
  have b'1 : b' ≤ 1 := by nlinarith
  have hb3 : b * (3 * a + 3) ≤ 6 * a := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [a0, a1, b'0, b'1]
  · intro j; fin_cases j <;> msimp
    · exact segQ 0 le_rfl (by simp)
    · exact segQ 1 a0 (by simp)
    · have hb'' : b' = 2 * a / (a + 1) := by field_simp; linarith
      subst hb''
      exact combo (segQ 1 a0 (by simp)) (segQ 3 zero_le_one (by simp)) (1 / (a + 1)) (a / (a + 1))
        (by positivity) (by positivity) (by field_simp; try ring) (by vtac)
    · exact segQ 3 zero_le_one (by simp)
  · intro j; fin_cases j
    · exact ⟨(-3, 1), 0, le_rfl, by ktac, by ktac, by ktac⟩
    · exact ⟨(-1, 2), 3 * a, by positivity, by ktac, by ktac, by ktac⟩
    · exact ⟨(2 * a, 3 - a), 6 * a, by positivity, by ktac, by ktac, by ktac⟩
    · exact ⟨(1, 0), 3, by norm_num, by ktac, by ktac, by ktac⟩

lemma cl2_even {a a' b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) (a0 : 0 ≤ a) (ha : a ≤ a')
    (ha' : a' * (b + 1) = 2 * b) : Cl2 ![1, a, b, 0] ![1, a', b, 0] := by
  have a'0 : 0 ≤ a' := a0.trans ha
  have a'1 : a' ≤ 1 := by nlinarith
  have ha3 : a * (3 * b + 3) ≤ 6 * b := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [b0, b1, a'0, a'1]
  · intro j; fin_cases j <;> msimp
    · exact segQ 0 zero_le_one (by simp)
    · have ha'' : a' = 2 * b / (b + 1) := by field_simp; linarith
      subst ha''
      exact combo (segQ 0 zero_le_one (by simp)) (segQ 2 b0 (by simp)) (b / (b + 1)) (1 / (b + 1))
        (by positivity) (by positivity) (by field_simp; try ring) (by vtac)
    · exact segQ 2 b0 (by simp)
    · exact segQ 3 le_rfl (by simp)
  · intro j; fin_cases j
    · exact ⟨(0, 1), 3, by norm_num, by ktac, by ktac, by ktac⟩
    · exact ⟨(3 - b, 2 * b), 6 * b, by positivity, by ktac, by ktac, by ktac⟩
    · exact ⟨(2, -1), 3 * b, by positivity, by ktac, by ktac, by ktac⟩
    · exact ⟨(1, -3), 0, le_rfl, by ktac, by ktac, by ktac⟩

lemma cl2_full : Cl2 ![1, 1/2, 1/2, 1] ![1, 1, 1, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp
  · intro j; fin_cases j <;> msimp
    · exact segQ 0 zero_le_one (by simp)
    · exact combo (segQ 0 zero_le_one (by simp)) (segQ 3 zero_le_one (by simp)) (2/3) (1/3)
        (by norm_num) (by norm_num) (by norm_num) (by vtac)
    · exact combo (segQ 0 zero_le_one (by simp)) (segQ 3 zero_le_one (by simp)) (1/3) (2/3)
        (by norm_num) (by norm_num) (by norm_num) (by vtac)
    · exact segQ 3 zero_le_one (by simp)
  · intro j; fin_cases j <;> exact ⟨(1, 1), 3, by norm_num, by ktac, by ktac, by ktac⟩

end Bergman

end part_BL3

section part_BL4

namespace Bergman

/-! ### Extra closure cases (for the generators themselves) -/

lemma cl1_single1 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Cl1 ![0, s, 0] ![0, s, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [h0, h1]
  · intro i; fin_cases i <;> msimp
    all_goals first
      | exact ⟨segP 1 (by simp [abs_of_nonneg h0]), segP 1 (by simp [abs_of_nonneg h0])⟩
      | exact ⟨segP _ (by simp), segP _ (by simp)⟩
  · intro i; fin_cases i
    · exact ⟨(1, -1), 0, le_rfl, by ktac, by ktac, by ktac⟩
    · exact ⟨(0, 1), s, h0, by ktac, by ktac, by ktac⟩
    · exact ⟨(1, -1), 0, le_rfl, by ktac, by ktac, by ktac⟩

lemma cl2_X1 : Cl2 ![1, 1/2, 0, 0] ![1, 1/2, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro j; fin_cases j <;> msimp
    · exact segQ 0 zero_le_one (by simp)
    · exact segQ 1 (by norm_num) (by simp)
    · exact segQ 2 le_rfl (by simp)
    · exact segQ 3 le_rfl (by simp)
  · intro j; fin_cases j
    · exact ⟨(0, 1), 3, by norm_num, by ktac, by ktac, by ktac⟩
    · exact ⟨(1, 0), 1/2, by norm_num, by ktac, by ktac, by ktac⟩
    · exact ⟨(2, -1), 0, le_rfl, by ktac, by ktac, by ktac⟩
    · exact ⟨(1, -3), 0, le_rfl, by ktac, by ktac, by ktac⟩

lemma cl2_X3 : Cl2 ![0, 0, 1/2, 1] ![0, 0, 1/2, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro j; fin_cases j <;> msimp
    · exact segQ 0 le_rfl (by simp)
    · exact segQ 1 le_rfl (by simp)
    · exact segQ 2 (by norm_num) (by simp)
    · exact segQ 3 zero_le_one (by simp)
  · intro j; fin_cases j
    · exact ⟨(-3, 1), 0, le_rfl, by ktac, by ktac, by ktac⟩
    · exact ⟨(-1, 2), 0, le_rfl, by ktac, by ktac, by ktac⟩
    · exact ⟨(0, 1), 1/2, by norm_num, by ktac, by ktac, by ktac⟩
    · exact ⟨(1, 0), 3, by norm_num, by ktac, by ktac, by ktac⟩

/-! ### The lattice operations of `RelConv(S)` and the generated sublattice -/

/-- Join in `RelConv(S)`: the relative convex hull of the union. -/
def join (x y : Set E) : Set E := convexHull ℝ (x ∪ y) ∩ S
/-- Meet in `RelConv(S)`: intersection. -/
def meet (x y : Set E) : Set E := x ∩ y

noncomputable section

/-- `X1 = T1 ∪ Q1 ∪ ½Q2`. -/
def X1 : Set E := Seg ![1, 0, 0] ![1, 1/2, 0, 0]
/-- `X2 = T2 ∪ Q2 ∪ Q3`. -/
def X2 : Set E := Seg ![0, 1, 0] ![0, 1, 1, 0]
/-- `X3 = T3 ∪ ½Q3 ∪ Q4`. -/
def X3 : Set E := Seg ![0, 0, 1] ![0, 0, 1/2, 1]

/-- The sublattice of `RelConv(S)` generated by `X1, X2, X3`: the smallest family containing
them and closed under `meet` and `join`. -/
inductive Gen : Set E → Prop
  | x1 : Gen X1
  | x2 : Gen X2
  | x3 : Gen X3
  | meet {x y : Set E} : Gen x → Gen y → Gen (meet x y)
  | join {x y : Set E} : Gen x → Gen y → Gen (join x y)

lemma relconv_of_cl {c : Fin 3 → ℝ} {d : Fin 4 → ℝ} (hc : ∀ i, 0 ≤ c i) (hd : ∀ j, 0 ≤ d j)
    (h1 : Cl1 c c) (h2 : Cl2 d d) : Seg c d ⊆ S ∧ convexHull ℝ (Seg c d) ∩ S = Seg c d := by
  have e := closure_eq hc hd h1 h2
  exact ⟨fun x hx => (e.symm ▸ hx : x ∈ convexHull ℝ (Seg c d) ∩ S).2, e⟩

/-- Every member of the generated family is a relatively convex subset of `S`. -/
theorem Gen.relconv {x : Set E} (h : Gen x) : x ⊆ S ∧ convexHull ℝ x ∩ S = x := by
  induction h with
  | x1 =>
    unfold X1
    exact relconv_of_cl (by intro i; fin_cases i <;> norm_num)
      (by intro i; fin_cases i <;> norm_num) (cl1_single0 zero_le_one le_rfl) cl2_X1
  | x2 =>
    unfold X2
    exact relconv_of_cl (by intro i; fin_cases i <;> norm_num)
      (by intro i; fin_cases i <;> norm_num) (cl1_single1 zero_le_one le_rfl)
      (cl2_closed zero_le_one le_rfl zero_le_one le_rfl)
  | x3 =>
    unfold X3
    exact relconv_of_cl (by intro i; fin_cases i <;> norm_num)
      (by intro i; fin_cases i <;> norm_num) (cl1_single2 zero_le_one le_rfl) cl2_X3
  | @meet x y _ _ hx hy =>
    refine ⟨fun z hz => hx.1 hz.1, ?_⟩
    apply Set.Subset.antisymm
    · intro z ⟨hz, hS⟩
      exact ⟨hx.2 ▸ ⟨convexHull_mono Set.inter_subset_left hz, hS⟩,
        hy.2 ▸ ⟨convexHull_mono Set.inter_subset_right hz, hS⟩⟩
    · intro z hz
      exact ⟨subset_convexHull ℝ _ hz, hx.1 hz.1⟩
  | @join x y _ _ _ _ =>
    refine ⟨Set.inter_subset_right, ?_⟩
    apply Set.Subset.antisymm
    · intro z ⟨hz, hS⟩
      refine ⟨?_, hS⟩
      have := convexHull_mono (Set.inter_subset_left (s := convexHull ℝ (x ∪ y)) (t := S)) hz
      rwa [(convex_convexHull ℝ (x ∪ y)).convexHull_eq] at this
    · intro z hz
      exact ⟨subset_convexHull ℝ _ hz, hz.2⟩

lemma join_Seg {c c' c'' cs : Fin 3 → ℝ} {d d' d'' ds : Fin 4 → ℝ}
    (hc : ∀ i, c'' i = max (c i) (c' i)) (hd : ∀ j, d'' j = max (d j) (d' j))
    (hc0 : ∀ i, 0 ≤ c'' i) (hd0 : ∀ j, 0 ≤ d'' j) (h1 : Cl1 c'' cs) (h2 : Cl2 d'' ds) :
    join (Seg c d) (Seg c' d') = Seg cs ds := by
  unfold join; rw [Seg_union hc hd]; exact closure_eq hc0 hd0 h1 h2

lemma meet_Seg {c c' c'' : Fin 3 → ℝ} {d d' d'' : Fin 4 → ℝ}
    (hc : ∀ i, c'' i = min (c i) (c' i)) (hd : ∀ j, d'' j = min (d j) (d' j))
    (h0 : ∀ i, 0 ≤ c'' i) : meet (Seg c d) (Seg c' d') = Seg c'' d'' := Seg_inter hc hd h0

macro "vt" : tactic => `(tactic| (intro i; fin_cases i <;> simp <;> (try norm_num) <;>
  (try linarith) <;> (try positivity)))

example : meet X1 X2 = Seg ![0, 0, 0] ![0, 1/2, 0, 0] := by
  unfold X1 X2; exact meet_Seg (by vt) (by vt) (by vt)

end

end Bergman

end part_BL4

section part_BL5

namespace Bergman

noncomputable section

/-! ### The ascending chain -/

/-- `y n = 1 / (1 + 2^{-n})`, by its recursion. -/
def y : ℕ → ℝ
  | 0 => 1 / 2
  | n + 1 => 2 * y n / (y n + 1)

lemma y_bounds (n : ℕ) : 1 / 2 ≤ y n ∧ y n < 1 := by
  induction n with
  | zero => simp [y]; norm_num
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [y]
    constructor
    · rw [le_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_one (by linarith)]; linarith

lemma y_succ (n : ℕ) : y (n + 1) * (y n + 1) = 2 * y n := by
  have := (y_bounds n).1
  simp only [y]; field_simp

lemma y_lt (n : ℕ) : y n < y (n + 1) := by
  obtain ⟨h1, h2⟩ := y_bounds n
  have := y_succ n
  nlinarith

lemma y_strictMono : StrictMono y := strictMono_nat_of_lt_succ y_lt

lemma y_half (n : ℕ) : 1 / 2 ≤ y n := (y_bounds n).1
lemma y_one (n : ℕ) : y n ≤ 1 := (y_bounds n).2.le
lemma y_zero : y 0 = 1 / 2 := rfl

/-- Bergman's chain `ρ_{2j+1}` (factor 1 is `{0}`). -/
def A (j : ℕ) : Set E := Seg ![0, 0, 0] ![0, y (2 * j), y (2 * j + 1), 0]

lemma A_zero : meet (join (meet X1 X2) X3) X2 = A 0 := by
  have h0 := y_half 0; have h1 := y_half 1; have h1' := y_one 1
  have hy0 : y 0 = 1 / 2 := rfl; have h0' := y_one 0
  unfold X1 X2 X3 A
  rw [meet_Seg (c'' := ![0, 0, 0]) (d'' := ![0, 1/2, 0, 0]) (by vt) (by vt) (by vt)]
  rw [join_Seg (c'' := ![0, 0, 1]) (d'' := ![0, y 0, 1/2, 1]) (cs := ![0, 0, 1])
    (ds := ![0, y 0, y 1, 1]) (by vt) (by vt) (by vt) (by vt) (cl1_single2 zero_le_one le_rfl)
    (cl2_odd (by linarith) (y_one 0) (by norm_num) (by linarith) (y_succ 0))]
  · exact meet_Seg (by vt) (by vt) (by vt)

lemma A_succ (j : ℕ) :
    meet (join (meet (join (A j) X1) X2) X3) X2 = A (j + 1) := by
  set n := 2 * j with hn
  have e : 2 * (j + 1) = n + 2 := by omega
  have b0 := y_half n; have b1 := y_half (n + 1); have b2 := y_half (n + 2)
  have b3 := y_half (n + 3)
  have c0 := y_one n; have c1 := y_one (n + 1); have c2 := y_one (n + 2); have c3 := y_one (n + 3)
  have l1 : y n ≤ y (n + 2) := y_strictMono.monotone (by omega)
  have l2 : y (n + 1) ≤ y (n + 3) := y_strictMono.monotone (by omega)
  unfold X1 X2 X3 A
  rw [e, ← hn]
  rw [join_Seg (c'' := ![1, 0, 0]) (d'' := ![1, y n, y (n + 1), 0]) (cs := ![1, 0, 0])
    (ds := ![1, y (n + 2), y (n + 1), 0]) (by vt) (by vt) (by vt) (by vt)
    (cl1_single0 zero_le_one le_rfl) (cl2_even (by linarith) c1 (by linarith) l1 (y_succ (n + 1)))]
  rw [meet_Seg (c'' := ![0, 0, 0]) (d'' := ![0, y (n + 2), y (n + 1), 0]) (by vt) (by vt) (by vt)]
  rw [join_Seg (c'' := ![0, 0, 1]) (d'' := ![0, y (n + 2), y (n + 1), 1]) (cs := ![0, 0, 1])
    (ds := ![0, y (n + 2), y (n + 3), 1]) (by vt) (by vt) (by vt) (by vt)
    (cl1_single2 zero_le_one le_rfl) (cl2_odd (by linarith) c2 (by linarith) l2 (y_succ (n + 2)))]
  exact meet_Seg (by vt) (by vt) (by vt)

lemma A_gen (j : ℕ) : Gen (A j) := by
  induction j with
  | zero => rw [← A_zero]; exact Gen.meet (Gen.join (Gen.meet Gen.x1 Gen.x2) Gen.x3) Gen.x2
  | succ j ih => rw [← A_succ]; exact Gen.meet (Gen.join (Gen.meet (Gen.join ih Gen.x1) Gen.x2) Gen.x3) Gen.x2

end

end Bergman

end part_BL5

section part_BL6

namespace Bergman

noncomputable section

/-! ### The descending chain -/

/-- Bergman's map `σ(Y1,Y2,Y3) = ((Y2 ∨ Y3) ∧ Y1, (Y1 ∨ Y3) ∧ Y2, (Y1 ∨ Y2) ∧ Y3)`. -/
def σ (t : Set E × Set E × Set E) : Set E × Set E × Set E :=
  (meet (join t.2.1 t.2.2) t.1, meet (join t.1 t.2.2) t.2.1, meet (join t.1 t.2.1) t.2.2)

def trip (s : ℝ) : Set E × Set E × Set E :=
  (Seg ![s, 0, 0] ![0, 1/2, 0, 0], Seg ![0, s, 0] ![0, 1/2, 1/2, 0], Seg ![0, 0, s] ![0, 0, 1/2, 0])

def T1 : Set E × Set E × Set E :=
  (Seg ![1/2, 0, 0] ![0, 1/2, 0, 0], Seg ![0, 1/2, 0] ![0, 1, 1, 0], Seg ![0, 0, 1/2] ![0, 0, 1/2, 0])

lemma σ_X : σ (X1, X2, X3) = T1 := by
  unfold σ T1 X1 X2 X3
  simp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only
  · rw [join_Seg (c'' := ![0, 1, 1]) (d'' := ![0, 1, 1, 1]) (cs := ![1/2, 1, 1])
      (ds := ![0, 1, 1, 1]) (by vt) (by vt) (by vt) (by vt) (cl1_pair12 one_pos le_rfl)
      (cl2_odd zero_le_one le_rfl zero_le_one le_rfl (by norm_num))]
    exact meet_Seg (by vt) (by vt) (by vt)
  · rw [join_Seg (c'' := ![1, 0, 1]) (d'' := ![1, 1/2, 1/2, 1]) (cs := ![1, 1/2, 1])
      (ds := ![1, 1, 1, 1]) (by vt) (by vt) (by vt) (by vt) (cl1_pair02 one_pos le_rfl) cl2_full]
    exact meet_Seg (by vt) (by vt) (by vt)
  · rw [join_Seg (c'' := ![1, 1, 0]) (d'' := ![1, 1, 1, 0]) (cs := ![1, 1, 1/2])
      (ds := ![1, 1, 1, 0]) (by vt) (by vt) (by vt) (by vt) (cl1_pair01 one_pos le_rfl)
      (cl2_even zero_le_one le_rfl zero_le_one le_rfl (by norm_num))]
    exact meet_Seg (by vt) (by vt) (by vt)

lemma σ_T1 : σ T1 = trip (1/2/2) := by
  have hs : (0 : ℝ) < 1/2 := by norm_num
  have hs1 : (1/2 : ℝ) ≤ 1 := by norm_num
  unfold σ T1 trip
  simp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only
  · rw [join_Seg (c'' := ![0, 1/2, 1/2]) (d'' := ![0, 1, 1, 0]) (cs := ![1/2/2, 1/2, 1/2])
      (ds := ![0, 1, 1, 0]) (by vt) (by vt) (by vt) (by vt) (cl1_pair12 hs hs1)
      (cl2_closed zero_le_one le_rfl zero_le_one le_rfl)]
    exact meet_Seg (by vt) (by vt) (by vt)
  · rw [join_Seg (c'' := ![1/2, 0, 1/2]) (d'' := ![0, 1/2, 1/2, 0]) (cs := ![1/2, 1/2/2, 1/2])
      (ds := ![0, 1/2, 1/2, 0]) (by vt) (by vt) (by vt) (by vt) (cl1_pair02 hs hs1)
      (cl2_closed hs.le hs1 hs.le hs1)]
    exact meet_Seg (by vt) (by vt) (by vt)
  · rw [join_Seg (c'' := ![1/2, 1/2, 0]) (d'' := ![0, 1, 1, 0]) (cs := ![1/2, 1/2, 1/2/2])
      (ds := ![0, 1, 1, 0]) (by vt) (by vt) (by vt) (by vt) (cl1_pair01 hs hs1)
      (cl2_closed zero_le_one le_rfl zero_le_one le_rfl)]
    exact meet_Seg (by vt) (by vt) (by vt)

lemma σ_trip {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : σ (trip s) = trip (s / 2) := by
  have h2 : (0 : ℝ) < 1/2 := by norm_num
  have h21 : (1/2 : ℝ) ≤ 1 := by norm_num
  unfold σ trip
  simp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only
  · rw [join_Seg (c'' := ![0, s, s]) (d'' := ![0, 1/2, 1/2, 0]) (cs := ![s/2, s, s])
      (ds := ![0, 1/2, 1/2, 0]) (by vt) (by vt) (by vt) (by vt) (cl1_pair12 hs hs1)
      (cl2_closed h2.le h21 h2.le h21)]
    exact meet_Seg (by vt) (by vt) (by vt)
  · rw [join_Seg (c'' := ![s, 0, s]) (d'' := ![0, 1/2, 1/2, 0]) (cs := ![s, s/2, s])
      (ds := ![0, 1/2, 1/2, 0]) (by vt) (by vt) (by vt) (by vt) (cl1_pair02 hs hs1)
      (cl2_closed h2.le h21 h2.le h21)]
    exact meet_Seg (by vt) (by vt) (by vt)
  · rw [join_Seg (c'' := ![s, s, 0]) (d'' := ![0, 1/2, 1/2, 0]) (cs := ![s, s, s/2])
      (ds := ![0, 1/2, 1/2, 0]) (by vt) (by vt) (by vt) (by vt) (cl1_pair01 hs hs1)
      (cl2_closed h2.le h21 h2.le h21)]
    exact meet_Seg (by vt) (by vt) (by vt)

/-- scale of the snowflake part of `τ_{k+2}`: `sc k = 2^{-(k+2)}`. -/
def sc : ℕ → ℝ
  | 0 => 1 / 2 / 2
  | k + 1 => sc k / 2

lemma sc_bounds (k : ℕ) : 0 < sc k ∧ sc k ≤ 1 := by
  induction k with
  | zero => simp [sc]; norm_num
  | succ k ih => simp only [sc]; constructor <;> linarith [ih.1, ih.2]

lemma sc_lt (k : ℕ) : sc (k + 1) < sc k := by simp only [sc]; linarith [(sc_bounds k).1]

lemma sc_strictAnti : StrictAnti sc := strictAnti_nat_of_succ_lt sc_lt

lemma iter_X (k : ℕ) : σ^[k + 2] (X1, X2, X3) = trip (sc k) := by
  induction k with
  | zero => simp only [Function.iterate_succ, Function.comp, Function.iterate_zero, id, σ_X, σ_T1]; rfl
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Function.iterate_succ_apply', ih,
      σ_trip (sc_bounds k).1 (sc_bounds k).2]
    rfl

lemma iter_gen (k : ℕ) : Gen (σ^[k] (X1, X2, X3)).1 ∧ Gen (σ^[k] (X1, X2, X3)).2.1 ∧
    Gen (σ^[k] (X1, X2, X3)).2.2 := by
  induction k with
  | zero => exact ⟨Gen.x1, Gen.x2, Gen.x3⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨Gen.meet (Gen.join h2 h3) h1, Gen.meet (Gen.join h1 h3) h2,
      Gen.meet (Gen.join h1 h2) h3⟩

/-- `τ_{k+2}`, the first component of `σ^{k+2}(X1, X2, X3)`. -/
def τ (k : ℕ) : Set E := (σ^[k + 2] (X1, X2, X3)).1

lemma τ_eq (k : ℕ) : τ k = Seg ![sc k, 0, 0] ![0, 1/2, 0, 0] := by
  unfold τ; rw [iter_X]; rfl

/-! ### The antichain -/

/-- `e_j = ρ_{2j+1} ∨ τ_{j+2}`. -/
def e (j : ℕ) : Set E := join (A j) (τ j)

lemma e_eq (j : ℕ) : e j = Seg ![sc j, 0, 0] ![0, y (2 * j), y (2 * j + 1), 0] := by
  have a0 := y_half (2 * j); have a1 := y_one (2 * j)
  have b0 := y_half (2 * j + 1); have b1 := y_one (2 * j + 1)
  have s0 := (sc_bounds j).1; have s1 := (sc_bounds j).2
  unfold e A; rw [τ_eq]
  exact join_Seg (by vt) (by vt) (by vt) (by vt) (cl1_single0 s0.le s1)
    (cl2_closed (by linarith) a1 (by linarith) b1)

/-! ### Main theorem -/

/-- **Bergman's question (Algebra Universalis 53 (2005), end of §12), relative case.**
For the set `S ⊂ ℝ⁴ = ℝ² × ℝ²` (three segments through 0 in the first plane, four segments from
0 in the second) and the three sets `X1, X2, X3 ⊆ S`, the sublattice of `RelConv(S)` they generate
(meet = intersection, join = `convexHull ℝ (x ∪ y) ∩ S`) consists of relatively convex subsets of
`S` and contains an infinite strictly ascending chain, an infinite strictly descending chain, and
an infinite antichain. -/
theorem bergman_three_generators :
    (∀ x, Gen x → x ⊆ S ∧ convexHull ℝ x ∩ S = x) ∧
    (∃ f : ℕ → Set E, (∀ k, Gen (f k)) ∧ StrictMono f) ∧
    (∃ g : ℕ → Set E, (∀ k, Gen (g k)) ∧ StrictAnti g) ∧
    (∃ h : ℕ → Set E, (∀ k, Gen (h k)) ∧ ∀ i j, i ≠ j → ¬ h i ⊆ h j) := by
  have z3 : ∀ i, (0:ℝ) ≤ (![0, 0, 0] : Fin 3 → ℝ) i := by vt
  refine ⟨fun x hx => hx.relconv, ⟨A, A_gen, ?_⟩, ⟨τ, fun k => (iter_gen (k + 2)).1, ?_⟩,
    ⟨e, fun j => Gen.join (A_gen j) (iter_gen (j + 2)).1, ?_⟩⟩
  · refine strictMono_nat_of_lt_succ fun j => ?_
    have h4 : ∀ i, (0:ℝ) ≤ (![0, y (2 * (j + 1)), y (2 * (j + 1) + 1), 0] : Fin 4 → ℝ) i := by
      have := y_half (2 * (j + 1)); have := y_half (2 * (j + 1) + 1); vt
    have h4' : ∀ i, (0:ℝ) ≤ (![0, y (2 * j), y (2 * j + 1), 0] : Fin 4 → ℝ) i := by
      have := y_half (2 * j); have := y_half (2 * j + 1); vt
    have l1 : y (2 * j) < y (2 * (j + 1)) := y_strictMono (by omega)
    have l2 : y (2 * j + 1) < y (2 * (j + 1) + 1) := y_strictMono (by omega)
    refine lt_of_le_not_ge ?_ ?_
    · exact (Seg_subset_iff z3 h4).2 ⟨fun i => le_rfl, by vt⟩
    · intro h
      have := ((Seg_subset_iff z3 h4').1 h).2 1
      simp at this; linarith
  · refine strictAnti_nat_of_succ_lt fun k => ?_
    rw [τ_eq, τ_eq]
    have s0 := (sc_bounds k).1; have s1 := (sc_bounds (k + 1)).1; have l := sc_lt k
    have h3 : ∀ i, (0:ℝ) ≤ (![sc k, 0, 0] : Fin 3 → ℝ) i := by vt
    have h3' : ∀ i, (0:ℝ) ≤ (![sc (k + 1), 0, 0] : Fin 3 → ℝ) i := by vt
    have h4 : ∀ i, (0:ℝ) ≤ (![0, 1/2, 0, 0] : Fin 4 → ℝ) i := by vt
    refine lt_of_le_not_ge ?_ ?_
    · exact (Seg_subset_iff h3 h4).2 ⟨by vt, fun i => le_rfl⟩
    · intro h
      have := ((Seg_subset_iff h3' h4).1 h).1 0
      simp at this; linarith
  · intro i j hij h
    rw [e_eq, e_eq] at h
    have hj3 : ∀ k, (0:ℝ) ≤ (![sc j, 0, 0] : Fin 3 → ℝ) k := by
      have := (sc_bounds j).1; vt
    have hj4 : ∀ k, (0:ℝ) ≤ (![0, y (2 * j), y (2 * j + 1), 0] : Fin 4 → ℝ) k := by
      have := y_half (2 * j); have := y_half (2 * j + 1); vt
    obtain ⟨hc, hd⟩ := (Seg_subset_iff hj3 hj4).1 h
    rcases lt_or_gt_of_ne hij with hl | hl
    · have := hc 0; simp at this; linarith [sc_strictAnti hl]
    · have := hd 1; simp at this; linarith [y_strictMono (show 2 * j < 2 * i by omega)]

end

end Bergman

end part_BL6

#print axioms Bergman.bergman_three_generators
