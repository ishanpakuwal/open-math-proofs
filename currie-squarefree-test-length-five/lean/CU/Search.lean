import CU.Words

/-!
# Finite facts by exhaustive search (kernel-checked)

For each word `wd` with `MustOcc S wd`, no square-free word of length 33 avoiding the class's
forbidden factors avoids `wd`. Words are stored reversed (newest letter first).
-/

namespace CU

def noSqPref (v : List (Fin 3)) : Bool :=
  (List.range (v.length / 2)).all (fun p => v.take (p+1) != (v.drop (p+1)).take (p+1))

def forbEnd (S : Bool) : List (Fin 3) → Bool
  | z :: y :: x :: _ => Forb3 S x y z
  | _ => false

def good (S : Bool) (wd : List (Fin 3)) (v : List (Fin 3)) : Bool :=
  noSqPref v && !forbEnd S v && !(wd.length ≤ v.length && v.take wd.length == wd.reverse)

def lvl (S : Bool) (wd : List (Fin 3)) : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n+1 => (lvl S wd n).flatMap (fun v =>
      ([0, 1, 2] : List (Fin 3)).filterMap (fun x => if good S wd (x :: v) then some (x :: v) else none))

theorem mem_lvl (S : Bool) (wd : List (Fin 3)) : ∀ n (v : List (Fin 3)), v.length = n →
    (∀ d < n, good S wd (v.drop d) = true) → v ∈ lvl S wd n := by
  intro n
  induction n with
  | zero => intro v hv _; simp [List.length_eq_zero_iff.mp hv, lvl]
  | succ n ih =>
    intro v hv hg
    obtain ⟨x, v', rfl⟩ : ∃ x v', v = x :: v' := by
      cases v with
      | nil => simp at hv
      | cons x v' => exact ⟨x, v', rfl⟩
    have hv' : v'.length = n := by simpa using hv
    have h1 := ih v' hv' (fun d hd => by simpa using hg (d+1) (by omega))
    have h0 := hg 0 (by omega)
    simp only [List.drop_zero] at h0
    simp only [lvl, List.mem_flatMap, List.mem_filterMap]
    refine ⟨v', h1, x, ?_, by simp [h0]⟩
    fin_cases x <;> simp

def cands : List (List (Fin 3)) :=
  (List.finRange 3).flatMap (fun x => (List.finRange 3).flatMap (fun y => (List.finRange 3).flatMap
    (fun z => [x, y, z] :: (List.finRange 3).map (fun u => [x, y, z, u]))))

theorem mem_cands {S : Bool} {wd : List (Fin 3)} (h : MustOcc S wd = true) : wd ∈ cands := by
  match wd, h with
  | [x, y, z], _ => simp [cands]
  | [x, y, z, u], _ => simp [cands]

set_option maxRecDepth 100000 in
theorem search_all : ∀ S : Bool, ∀ wd ∈ cands, MustOcc S wd = true → lvl S wd 33 = [] := by
  decide +kernel

section
variable {w : ℕ → Fin 3}

theorem rev_seg_getElem (m t : ℕ) (ht : t < ((seg w 0 m).reverse).length) :
    ((seg w 0 m).reverse)[t] = w (m - 1 - t) := by
  rw [List.getElem_reverse]; simp [seg]
  all_goals (try congr 1); all_goals (try simp at ht); all_goals omega

theorem rev_seg_drop (m d : ℕ) : ((seg w 0 m).reverse).drop d = (seg w 0 (m - d)).reverse := by
  apply List.ext_getElem
  · simp
  · intro t h1 h2
    rw [List.getElem_drop, rev_seg_getElem, rev_seg_getElem]
    · congr 1; simp at h1; omega

theorem good_prefix (S : Bool) (wd : List (Fin 3))
    (hsf : ∀ i p, 0 < p → ∃ l < p, w (i+l) ≠ w (i+p+l))
    (hav : ∀ l, Forb3 S (w l) (w (l+1)) (w (l+2)) = false) (hno : ¬ Occ w wd) (m : ℕ) (hm : 0 < m) :
    good S wd (seg w 0 m).reverse = true := by
  obtain ⟨v, hv⟩ : ∃ v, v = (seg w 0 m).reverse := ⟨_, rfl⟩
  rw [← hv]
  have hvl : v.length = m := by simp [hv]
  have gv : ∀ t (ht : t < v.length), v[t] = w (m - 1 - t) := fun t ht => by
    subst hv; exact rev_seg_getElem m t ht
  simp only [good, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- no square ending at the last letter
    simp only [noSqPref, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq]
    intro p hp heq
    obtain ⟨l, hl, hne⟩ := hsf (m - 2*(p+1)) (p+1) (by omega)
    apply hne
    have h1 : (v.take (p+1))[p - l]? = ((v.drop (p+1)).take (p+1))[p - l]? := by rw [heq]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
    simp only [Option.some.injEq] at h1
    rw [gv _ (by omega), gv _ (by omega)] at h1
    rw [show m - 2*(p+1) + l = m - 1 - (p + 1 + (p - l)) by omega,
      show m - 2*(p+1) + (p+1) + l = m - 1 - (p - l) by omega]
    exact h1.symm
  · -- no forbidden factor ending at the last letter
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | h3
    · simp [hv, seg, forbEnd]
    · simp [hv, seg, forbEnd, List.range_succ]
    · obtain ⟨z, y, x, r, hr⟩ : ∃ z y x r, v = z :: y :: x :: r := by
        rcases v with _ | ⟨z, _ | ⟨y, _ | ⟨x, r⟩⟩⟩
        all_goals (try (simp at hvl; omega))
        exact ⟨z, y, x, r, rfl⟩
      have ez : z = w (m-1) := by have := gv 0 (by omega); simp [hr] at this; simpa using this
      have ey : y = w (m-2) := by have := gv 1 (by omega); simp [hr] at this; rw [this]; congr 1
      have ex : x = w (m-3) := by have := gv 2 (by omega); simp [hr] at this; rw [this]; congr 1
      rw [hr, forbEnd, ez, ey, ex]
      have := hav (m-3)
      rwa [show m - 3 + 1 = m - 2 by omega, show m - 3 + 2 = m - 1 by omega] at this
  · -- the target does not end at the last letter
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le, beq_eq_false_iff_ne, ne_eq]
    by_contra hh
    push Not at hh
    obtain ⟨hl, heq⟩ := hh
    apply hno
    refine ⟨m - wd.length, fun d hd => ?_⟩
    have h1 : (v.take wd.length)[wd.length - 1 - d]? = wd.reverse[wd.length - 1 - d]? := by rw [heq]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse] at h1
    simp only [Option.some.injEq] at h1
    rw [gv _ (by omega)] at h1
    rw [show m - wd.length + d = m - 1 - (wd.length - 1 - d) by omega, h1]
    congr 1; omega

/-- Every word required by `MustOcc` occurs in every infinite square-free word of the class. -/
theorem mustOcc_occ (S : Bool) (hsf : ∀ i p, 0 < p → ∃ l < p, w (i+l) ≠ w (i+p+l))
    (hav : ∀ l, Forb3 S (w l) (w (l+1)) (w (l+2)) = false) :
    ∀ wd, MustOcc S wd = true → Occ w wd := by
  intro wd hwd
  by_contra hno
  have hmem := mem_lvl S wd 33 (seg w 0 33).reverse (by simp) (fun d hd => by
    rw [rev_seg_drop]; exact good_prefix S wd hsf hav hno (33 - d) (by omega))
  rw [search_all S wd (mem_cands hwd) hwd] at hmem
  simp at hmem

end
end CU
