import KnuthLeaper.Build

namespace KL
open List

lemma M_iff (k : ℕ) (a b : ℕ × ℕ) : M k a b ↔
    ((a.1 = b.1 + 1 ∨ b.1 = a.1 + 1) ∧ (a.2 = b.2 + 2*k ∨ b.2 = a.2 + 2*k)) ∨
    ((a.1 = b.1 + 2*k ∨ b.1 = a.1 + 2*k) ∧ (a.2 = b.2 + 1 ∨ b.2 = a.2 + 1)) := by
  unfold M Nat.dist; omega

lemma isChain_map_range {R : α → α → Prop} (f : ℕ → α) (m : ℕ)
    (h : ∀ i, i + 1 < m → R (f i) (f (i+1))) : IsChain R ((range m).map f) := by
  rw [isChain_map, isChain_range]
  intro i hi; exact h i (by omega)

lemma chain_zu (k xa xb y0 m : ℕ) (h : xb = xa + 2*k ∨ xa = xb + 2*k) :
    IsChain (M k) (zu xa xb y0 m) := by
  apply isChain_map_range; intro i _; rw [M_iff]; simp only
  split_ifs <;> omega

lemma chain_zd (k xa xb y0 m : ℕ) (h : xb = xa + 2*k ∨ xa = xb + 2*k) (hm : m ≤ y0 + 1) :
    IsChain (M k) (zd xa xb y0 m) := by
  apply isChain_map_range; intro i _; rw [M_iff]; simp only
  split_ifs <;> omega

lemma chain_sweepU (k x0 r0 r1 m : ℕ) (h : r1 = r0 + 2*k ∨ r0 = r1 + 2*k) :
    IsChain (M k) (sweepU x0 r0 r1 m) := by
  apply isChain_map_range; intro i _; rw [M_iff]; simp only
  split_ifs <;> omega

lemma chain_sweepD (k x0 r0 r1 m : ℕ) (h : r1 = r0 + 2*k ∨ r0 = r1 + 2*k) (hm : m ≤ x0 + 1) :
    IsChain (M k) (sweepD x0 r0 r1 m) := by
  apply isChain_map_range; intro i _; rw [M_iff]; simp only
  split_ifs <;> omega

lemma head?_map_range (f : ℕ → α) (m : ℕ) (hm : 1 ≤ m) : ((range m).map f).head? = some (f 0) := by
  rw [head?_map, head?_range, if_neg (by omega)]; rfl

lemma getLast?_map_range (f : ℕ → α) (m : ℕ) (hm : 1 ≤ m) :
    ((range m).map f).getLast? = some (f (m - 1)) := by
  rw [getLast?_map, getLast?_range, if_neg (by omega)]; rfl

lemma head?_zu (xa xb y0 m : ℕ) (hm : 1 ≤ m) : (zu xa xb y0 m).head? = some (xa, y0) := by
  rw [zu, head?_map_range _ _ hm]; simp
lemma getLast?_zu (xa xb y0 m : ℕ) (hm : 1 ≤ m) : (zu xa xb y0 m).getLast? =
    some (if (m-1) % 2 = 0 then xa else xb, y0 + (m-1)) := by
  rw [zu, getLast?_map_range _ _ hm]
lemma head?_zd (xa xb y0 m : ℕ) (hm : 1 ≤ m) : (zd xa xb y0 m).head? = some (xa, y0) := by
  rw [zd, head?_map_range _ _ hm]; simp
lemma getLast?_zd (xa xb y0 m : ℕ) (hm : 1 ≤ m) : (zd xa xb y0 m).getLast? =
    some (if (m-1) % 2 = 0 then xa else xb, y0 - (m-1)) := by
  rw [zd, getLast?_map_range _ _ hm]
lemma head?_sweepU (x0 r0 r1 m : ℕ) (hm : 1 ≤ m) : (sweepU x0 r0 r1 m).head? = some (x0, r0) := by
  rw [sweepU, head?_map_range _ _ hm]; simp
lemma getLast?_sweepU (x0 r0 r1 m : ℕ) (hm : 1 ≤ m) : (sweepU x0 r0 r1 m).getLast? =
    some (x0 + (m-1), if (m-1) % 2 = 0 then r0 else r1) := by
  rw [sweepU, getLast?_map_range _ _ hm]
lemma head?_sweepD (x0 r0 r1 m : ℕ) (hm : 1 ≤ m) : (sweepD x0 r0 r1 m).head? = some (x0, r0) := by
  rw [sweepD, head?_map_range _ _ hm]; simp
lemma getLast?_sweepD (x0 r0 r1 m : ℕ) (hm : 1 ≤ m) : (sweepD x0 r0 r1 m).getLast? =
    some (x0 - (m-1), if (m-1) % 2 = 0 then r0 else r1) := by
  rw [sweepD, getLast?_map_range _ _ hm]

lemma ne_nil_of_head? {l : List α} {a : α} (h : l.head? = some a) : l ≠ [] := by
  rintro rfl; simp at h

lemma isChain_flatMap_range {R : α → α → Prop} (f : ℕ → List α) (m : ℕ)
    (hf : ∀ i < m, IsChain R (f i)) (hne : ∀ i < m, f i ≠ [])
    (hj : ∀ i, i + 1 < m → ∀ a ∈ (f i).getLast?, ∀ b ∈ (f (i+1)).head?, R a b) :
    IsChain R ((range m).flatMap f) ∧ (1 ≤ m → ((range m).flatMap f).getLast? = (f (m-1)).getLast?) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => hf i (by omega)) (fun i hi => hne i (by omega))
      (fun i hi => hj i (by omega))
    rw [List.range_succ, flatMap_append, flatMap_singleton]
    refine ⟨isChain_append.mpr ⟨ih1, hf m (by omega), ?_⟩, ?_⟩
    · intro a ha b hb
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at ha
      · rw [ih2 hm] at ha
        have := hj (m-1) (by omega)
        rw [show m - 1 + 1 = m by omega] at this
        exact this a ha b hb
    · intro _
      rw [getLast?_append, Nat.add_sub_cancel]
      obtain ⟨z, hz⟩ : ∃ z, (f m).getLast? = some z := by
        cases h : (f m).getLast? with
        | none => exact absurd (getLast?_eq_none_iff.mp h) (hne m (by omega))
        | some z => exact ⟨z, rfl⟩
      rw [hz]; rfl

lemma head?_flatMap_range (f : ℕ → List α) (m : ℕ) (hm : 1 ≤ m) (hne : f 0 ≠ []) :
    ((range m).flatMap f).head? = (f 0).head? := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [range_succ_eq_map, flatMap_cons, head?_append]
  obtain ⟨z, hz⟩ : ∃ z, (f 0).head? = some z := by
    cases h : (f 0).head? with
    | none => exact absurd (head?_eq_none_iff.mp h) hne
    | some z => exact ⟨z, rfl⟩
  rw [hz]; rfl

end KL
