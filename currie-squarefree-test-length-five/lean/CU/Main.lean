import CU.Search

/-!
# Currie's Problem 1: the optimal test length is 5

Classes (letters `a, b, c` = `0, 1, 2`): `S = true` is S1 = {aba, cbc} (the class of vtm),
`S = false` is S2 = {aba, aca}. `w : ℕ → Fin 3` is an infinite square-free word of the class.
-/

namespace CU
variable {β : Type*}

/-- **Theorem (test length 5 suffices).** For every non-erasing morphism `f`, the image of `w` is
square-free (every finite factor has square-free image) iff `f` is square-free on all factors
of `w` of length at most 5. -/
theorem currie_test_length_five (S : Bool) (w : ℕ → Fin 3)
    (hsf : ∀ i p, 0 < p → ∃ l < p, w (i+l) ≠ w (i+p+l))
    (hav : ∀ l, Forb3 S (w l) (w (l+1)) (w (l+2)) = false)
    (f : Fin 3 → List β) (hne : ∀ x, f x ≠ []) :
    (∀ i n, SqFree (F f (seg w i n))) ↔ (∀ i n, n ≤ 5 → SqFree (F f (seg w i n))) :=
  ⟨fun h i n _ => h i n,
   fun h => five_suffices_of_occ S w hsf hav (mustOcc_occ S hsf hav) f hne h⟩

/-! ## Sharpness -/

def sqfreeB (u : List (Fin 10)) : Bool :=
  (List.range u.length).all fun p => (List.range (u.length + 1)).all fun q =>
    !(decide (0 < q) && decide (p + 2*q ≤ u.length) && (u.drop p).take q == (u.drop (p+q)).take q)

theorem sqfreeB_sound {u : List (Fin 10)} (h : sqfreeB u = true) : SqFree u := by
  intro x y z hu
  by_contra hy
  have hq : 0 < y.length := List.length_pos_of_ne_nil hy
  have hl := congrArg List.length hu
  simp only [List.length_append] at hl
  simp only [sqfreeB, List.all_eq_true, List.mem_range] at h
  have := h x.length (by omega) y.length (by omega)
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
    ne_eq] at this
  rcases this with (h1 | h1) | h1
  · omega
  · omega
  · apply h1; subst hu
    simp [List.drop_append, List.take_append]

theorem sqfree_prefix {u v : List (Fin 10)} (h : u <+: v) (hv : SqFree v) : SqFree u := by
  intro x y z hu
  obtain ⟨t, rfl⟩ := h
  exact hv x y (z ++ t) (by rw [hu]; simp)

/-- The morphism a ↦ A, b ↦ B, c ↦ CDJBABCJ (letters of the target coded as `Fin 10`). -/
def fsharp : Fin 3 → List (Fin 10)
  | 0 => [0]
  | 1 => [1]
  | 2 => [2, 3, 9, 1, 0, 1, 2, 9]

theorem fsharp_ne : ∀ x, fsharp x ≠ [] := by decide

theorem sharp4 : ∀ (S : Bool) (x0 x1 x2 x3 : Fin 3), x0 ≠ x1 → x1 ≠ x2 → x2 ≠ x3 →
    ¬ (x0 = x2 ∧ x1 = x3) → Forb3 S x0 x1 x2 = false → Forb3 S x1 x2 x3 = false →
    sqfreeB (F fsharp [x0, x1, x2, x3]) = true := by decide

set_option maxRecDepth 100000 in
theorem search5 : ∀ S : Bool, lvl S [2, 1, 0, 1, 2] 33 = [] := by decide +kernel

/-- **Sharpness.** For every infinite square-free word `w` of either class, `fsharp` is
square-free on all factors of length at most 4, but the image of `w` is not square-free
(`cbabc` occurs in `w` and its image contains a square). So 5 cannot be replaced by 4. -/
theorem currie_sharp (S : Bool) (w : ℕ → Fin 3)
    (hsf : ∀ i p, 0 < p → ∃ l < p, w (i+l) ≠ w (i+p+l))
    (hav : ∀ l, Forb3 S (w l) (w (l+1)) (w (l+2)) = false) :
    (∀ i n, n ≤ 4 → SqFree (F fsharp (seg w i n))) ∧ ¬ (∀ i n, SqFree (F fsharp (seg w i n))) := by
  constructor
  · intro i n hn
    have h4 : SqFree (F fsharp (seg w i 4)) := by
      have e : seg w i 4 = [w i, w (i+1), w (i+2), w (i+3)] := by simp [seg, List.range_succ]
      rw [e]
      apply sqfreeB_sound
      have s1 := hsf i 1 one_pos; have s2 := hsf (i+1) 1 one_pos; have s3 := hsf (i+2) 1 one_pos
      have t1 := hsf i 2 two_pos
      obtain ⟨l1, hl1, n1⟩ := s1; obtain ⟨l2, hl2, n2⟩ := s2; obtain ⟨l3, hl3, n3⟩ := s3
      obtain rfl : l1 = 0 := by omega
      obtain rfl : l2 = 0 := by omega
      obtain rfl : l3 = 0 := by omega
      refine sharp4 S _ _ _ _ (by simpa using n1) (by simpa [Nat.add_assoc] using n2)
        (by simpa [Nat.add_assoc] using n3) ?_ (hav i) (by simpa [Nat.add_assoc] using hav (i+1))
      rintro ⟨e1, e2⟩
      obtain ⟨l, hl, hne⟩ := t1
      interval_cases l
      · exact hne (by simpa using e1)
      · exact hne (by simpa [Nat.add_assoc] using e2)
    refine sqfree_prefix ?_ h4
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
    rw [hd, seg_add, F_append]; exact List.prefix_append _ _
  · intro hall
    have hocc : Occ w [2, 1, 0, 1, 2] := by
      by_contra hno
      have hmem := mem_lvl S [2, 1, 0, 1, 2] 33 (seg w 0 33).reverse (by simp) (fun d hd => by
        rw [rev_seg_drop]; exact good_prefix S _ hsf hav hno (33 - d) (by omega))
      rw [search5 S] at hmem
      simp at hmem
    obtain ⟨ι, hι⟩ := hocc
    have e : seg w ι 5 = [2, 1, 0, 1, 2] := by
      apply List.ext_getElem (by simp)
      intro d h1 h2
      rw [seg_getElem]; exact hι d (by simpa using h2)
    have := hall ι 5 [2, 3] [9, 1, 0, 1, 2] [3, 9, 1, 0, 1, 2, 9] (by rw [e]; decide)
    simp at this

end CU
