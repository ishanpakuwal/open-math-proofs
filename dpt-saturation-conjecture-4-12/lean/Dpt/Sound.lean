import Mathlib
import Dpt.Check
/-! Soundness of the search checker. -/
namespace Dpt

def Ffree (m : ℕ) (X : Finset ℕ) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → b ≠ c → a ≠ c → ∃ p ∈ allPP, ∀ j < m, pat a b c j ≠ p

def IsCol (m : ℕ) (X : Finset ℕ) (T : ℕ → Bool) : Prop := ∃ k < m, ∀ w ∈ X, T w = w.testBit k

def Creates (m : ℕ) (X : Finset ℕ) (T : ℕ → Bool) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ∀ p ∈ allPP, (∃ j < m, pat a b c j = p) ∨ (T a, T b, T c) = p

def Good (m : ℕ) (X : Finset ℕ) (T : ℕ → Bool) : Prop := IsCol m X T ∨ Creates m X T

def flipT (v j : ℕ) (w : ℕ) : Bool := if w = v then !v.testBit j else w.testBit j

def NonConst (m x : ℕ) : Prop := ∃ i < m, ∃ j < m, x.testBit i ≠ x.testBit j

structure Valid (m : ℕ) (X : Finset ℕ) : Prop where
  lt : ∀ x ∈ X, x < 2 ^ m
  nc : ∀ x ∈ X, NonConst m x
  ff : Ffree m X
  flip : ∀ v ∈ X, ∀ j < m, Good m X (flipT v j)

def Dead (m : ℕ) (R C : List ℕ) : Prop :=
  ∀ X : Finset ℕ, Valid m X → (∀ r ∈ R, r ∈ X) → (∀ x ∈ X, x ∈ C) → False

lemma fullF_iff (m a b c : ℕ) : fullF m a b c = true ↔ ∀ p ∈ allPP, ∃ j < m, pat a b c j = p := by
  simp [fullF, List.all_eq_true, List.any_eq_true]

lemma fullF_false {m : ℕ} {X : Finset ℕ} (hX : Ffree m X) {a b c : ℕ} (ha : a ∈ X) (hb : b ∈ X)
    (hc : c ∈ X) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) : fullF m a b c = false := by
  obtain ⟨p, hp, hmiss⟩ := hX a ha b hb c hc h1 h2 h3
  by_contra h
  rw [Bool.not_eq_false, fullF_iff] at h
  obtain ⟨j, hj, hpj⟩ := h p hp
  exact hmiss j hj hpj

lemma wit_iff (m v x y j : ℕ) : wit m v x y j = true ↔
    ((!v.testBit j, x.testBit j, y.testBit j) ∈ allPP ∧
     (∀ i < m, pat v x y i ≠ (!v.testBit j, x.testBit j, y.testBit j)) ∧
     ∀ p ∈ allPP, p ≠ (!v.testBit j, x.testBit j, y.testBit j) → ∃ i < m, pat v x y i = p) := by
  simp only [wit, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, List.any_eq_true, List.mem_range, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · intro i hi hpi
      have : (List.range m).any (fun i => pat v x y i == (!v.testBit j, x.testBit j, y.testBit j)) = true := by
        simp only [List.any_eq_true, List.mem_range, beq_iff_eq]; exact ⟨i, hi, hpi⟩
      simp_all
    · intro p hp hne
      rcases h3 p hp with h | h
      · exact absurd h hne
      · exact h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · simp only [Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range, beq_iff_eq, not_exists, not_and]
      exact h2
    · intro p hp
      by_cases hne : p = (!v.testBit j, x.testBit j, y.testBit j)
      · exact Or.inl hne
      · exact Or.inr (h3 p hp hne)

/-- transport of the witness property along a relabelling `q` of the three positions -/
lemma wit_of {m v x y j a b c : ℕ} (q qi : Pat → Pat) (hqi : ∀ p, q (qi p) = p)
    (hq : ∀ p, p ∈ allPP → q p ∈ allPP) (hqi' : ∀ p, p ∈ allPP → qi p ∈ allPP)
    (hpat : ∀ i, pat v x y i = q (pat a b c i)) {p0 : Pat}
    (ht : (!v.testBit j, x.testBit j, y.testBit j) = q p0) (hp0 : p0 ∈ allPP)
    (hmiss : ∀ i < m, pat a b c i ≠ p0) (hH : ∀ p ∈ allPP, p ≠ p0 → ∃ i < m, pat a b c i = p) :
    wit m v x y j = true := by
  have qinj : ∀ p p', q p = q p' → p = p' := by
    intro p p' h
    have key : ∀ r, qi (q r) = r ∨ True := fun _ => Or.inr trivial
    -- q is injective because it has a right inverse on a finite type
    have hsurj : Function.Surjective q := fun p => ⟨qi p, hqi p⟩
    have hinj : Function.Injective q := Finite.injective_iff_surjective.mpr hsurj
    exact hinj h
  rw [wit_iff, ht]
  refine ⟨hq _ hp0, ?_, ?_⟩
  · intro i hi h
    rw [hpat] at h
    exact hmiss i hi (qinj _ _ h)
  · intro p hp hne
    have hne' : qi p ≠ p0 := by
      intro h; apply hne; rw [← h, hqi]
    obtain ⟨i, hi, hpi⟩ := hH (qi p) (hqi' p hp) hne'
    exact ⟨i, hi, by rw [hpat, hpi, hqi]⟩

def swap23 : Pat → Pat := fun p => (p.1, p.2.2, p.2.1)
def swap12 : Pat → Pat := fun p => (p.2.1, p.1, p.2.2)
def rotL : Pat → Pat := fun p => (p.2.2, p.1, p.2.1)   -- (a,b,c) ↦ (c,a,b)
def rotR : Pat → Pat := fun p => (p.2.1, p.2.2, p.1)   -- inverse of rotL

lemma allPP_swap23 : ∀ p, p ∈ allPP → swap23 p ∈ allPP := by decide
lemma allPP_swap12 : ∀ p, p ∈ allPP → swap12 p ∈ allPP := by decide
lemma allPP_rotL : ∀ p, p ∈ allPP → rotL p ∈ allPP := by decide
lemma allPP_rotR : ∀ p, p ∈ allPP → rotR p ∈ allPP := by decide

lemma wit_symm {m v x y j : ℕ} (h : wit m v x y j = true) : wit m v y x j = true := by
  rw [wit_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact wit_of (a := v) (b := x) (c := y) swap23 swap23 (fun p => rfl) allPP_swap23 allPP_swap23
    (fun i => rfl) rfl h1 h2 h3

lemma ffreeL_true {m : ℕ} {X : Finset ℕ} (hX : Ffree m X) (L : List ℕ) (hL : ∀ r ∈ L, r ∈ X) :
    ffreeL m L = true := by
  simp only [ffreeL, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
  intro a ha b hb c hc
  by_cases h1 : a = b
  · simp [h1]
  by_cases h2 : b = c
  · simp [h2]
  by_cases h3 : a = c
  · simp [h3]
  right
  exact fullF_false hX (hL a ha) (hL b hb) (hL c hc) h1 h2 h3

lemma mem_pruneL {m : ℕ} {X : Finset ℕ} (hX : Ffree m X) (R C : List ℕ) (hR : ∀ r ∈ R, r ∈ X)
    (hC : ∀ x ∈ X, x ∈ C) : ∀ x ∈ X, x ∈ pruneL m R C := by
  intro x hx
  simp only [pruneL, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem, List.all_eq_true,
    beq_iff_eq, Bool.not_eq_true']
  refine ⟨hC x hx, ?_⟩
  by_cases hxR : x ∈ R
  · exact Or.inl hxR
  right
  intro a ha b hb
  by_cases hab : a = b
  · exact Or.inl hab
  right
  have hxa : x ≠ a := fun h => hxR (h ▸ ha)
  have hxb : x ≠ b := fun h => hxR (h ▸ hb)
  exact fullF_false hX hx (hR a ha) (hR b hb) hxa hab hxb

lemma children_cover {m : ℕ} {X : Finset ℕ} (hV : Valid m X) (R C : List ℕ) (v j : ℕ)
    (hR : ∀ r ∈ R, r ∈ X) (hC : ∀ x ∈ X, x ∈ C) (hv : v ∈ X) (hj : j < m) :
    ∃ ch ∈ children m R C v j, (∀ r ∈ ch.1, r ∈ X) ∧ ∀ x ∈ X, x ∈ ch.2 := by
  rcases hV.flip v hv j hj with ⟨k, hk, hcol⟩ | ⟨a, ha, b, hb, c, hc, hab, hbc, hac, hH⟩
  · -- twin column
    have hvk := hcol v hv
    simp only [flipT, if_pos rfl] at hvk
    have hkj : k ≠ j := by
      intro h; subst h; cases hb' : v.testBit k <;> simp [hb'] at hvk
    have hbits : v.testBit j ≠ v.testBit k := by
      intro h; rw [← h] at hvk; cases hb' : v.testBit j <;> simp [hb'] at hvk
    have hagree : ∀ w ∈ X, w = v ∨ w.testBit j = w.testBit k := by
      intro w hw
      by_cases hwv : w = v
      · exact Or.inl hwv
      · right; have := hcol w hw; simp only [flipT, if_neg hwv] at this; exact this
    refine ⟨(R, C.filter fun w => w == v || w.testBit j == w.testBit k), ?_, hR, ?_⟩
    · apply List.mem_append_left
      simp only [twinKids, List.mem_filterMap, List.mem_range]
      refine ⟨k, hk, ?_⟩
      have h1 : (k != j && (v.testBit j != v.testBit k)) = true := by
        simp [hkj, hbits]
      rw [if_pos h1]
      have h2 : (R.all (C.filter fun w => w == v || w.testBit j == w.testBit k).contains) = true := by
        simp only [List.all_eq_true, List.contains_iff_mem, List.mem_filter, Bool.or_eq_true,
          beq_iff_eq]
        intro r hr
        exact ⟨hC r (hR r hr), hagree r (hR r hr)⟩
      rw [if_pos h2]
    · intro x hx
      simp only [List.mem_filter, Bool.or_eq_true, beq_iff_eq]
      exact ⟨hC x hx, hagree x hx⟩
  · -- a witness triple
    obtain ⟨p0, hp0, hmiss⟩ := hV.ff a ha b hb c hc hab hbc hac
    have hT : (flipT v j a, flipT v j b, flipT v j c) = p0 := by
      rcases hH p0 hp0 with ⟨i, hi, hpi⟩ | h
      · exact absurd hpi (hmiss i hi)
      · exact h
    have hH' : ∀ p ∈ allPP, p ≠ p0 → ∃ i < m, pat a b c i = p := by
      intro p hp hne
      rcases hH p hp with h | h
      · exact h
      · exact absurd (h.symm.trans hT) hne
    -- v is one of a, b, c
    obtain ⟨x, hx, y, hy, hxy, hxv, hyv, hw⟩ : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ x ≠ v ∧ y ≠ v ∧
        wit m v x y j = true := by
      by_cases hva : a = v
      · subst hva
        refine ⟨b, hb, c, hc, hbc, Ne.symm hab, Ne.symm hac, ?_⟩
        refine wit_of (a := a) (b := b) (c := c) id id (fun _ => rfl) (fun _ h => h) (fun _ h => h)
          (fun i => rfl) ?_ hp0 hmiss hH'
        rw [← hT]; simp [flipT, hab.symm, hac.symm]
      by_cases hvb : b = v
      · subst hvb
        refine ⟨a, ha, c, hc, hac, hab, Ne.symm hbc, ?_⟩
        refine wit_of (a := a) (b := b) (c := c) swap12 swap12 (fun _ => rfl) allPP_swap12
          allPP_swap12 (fun i => rfl) ?_ hp0 hmiss hH'
        rw [← hT]; simp [flipT, swap12, hab, Ne.symm hbc]
      by_cases hvc : c = v
      · subst hvc
        refine ⟨a, ha, b, hb, hab, hac, hbc, ?_⟩
        refine wit_of (a := a) (b := b) (c := c) rotL rotR (fun _ => rfl) allPP_rotL
          allPP_rotR (fun i => rfl) ?_ hp0 hmiss hH'
        rw [← hT]; simp [flipT, rotL, hac, hbc]
      exfalso
      apply hmiss j hj
      rw [← hT]
      simp [pat, flipT, hva, hvb, hvc]
    -- order the pair
    have key : ∀ x' y', x' ∈ X → y' ∈ X → x' < y' → x' ≠ v → y' ≠ v → wit m v x' y' j = true →
        ∃ ch ∈ children m R C v j, (∀ r ∈ ch.1, r ∈ X) ∧ ∀ x ∈ X, x ∈ ch.2 := by
      intro x' y' hx' hy' hlt hx'v hy'v hw'
      have hR' : ∀ r ∈ x' :: y' :: R, r ∈ X := by
        intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | rfl | hr
        · exact hx'
        · exact hy'
        · exact hR r hr
      have hCp := mem_pruneL hV.ff (x' :: y' :: R) C hR' hC
      refine ⟨(x' :: y' :: R, pruneL m (x' :: y' :: R) C), ?_, hR', hCp⟩
      apply List.mem_append_right
      simp only [witKids, List.mem_flatMap, List.mem_filterMap]
      refine ⟨x', hC x' hx', y', hC y' hy', ?_⟩
      have h1 : (decide (x' < y') && x' != v && y' != v && wit m v x' y' j) = true := by
        simp [hlt, hx'v, hy'v, hw']
      rw [if_pos h1, if_pos (ffreeL_true hV.ff _ hR')]
      have h2 : ((x' :: y' :: R).all (pruneL m (x' :: y' :: R) C).contains) = true := by
        simp only [List.all_eq_true, List.contains_iff_mem]
        intro r hr; exact hCp r (hR' r hr)
      rw [if_pos h2]
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact key x y hx hy hlt hxv hyv hw
    · exact key y x hy hx hlt hyv hxv (wit_symm hw)

lemma foldl_none {α β : Type*} (g : α → β → Option β) (l : List α) :
    l.foldl (fun acc ch => acc.bind (g ch)) none = none := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa using ih

lemma foldl_some {α β : Type*} (g : α → β → Option β) (l : List α) (c0 r : β)
    (h : l.foldl (fun acc ch => acc.bind (g ch)) (some c0) = some r) :
    ∀ ch ∈ l, ∃ c r', g ch c = some r' := by
  induction l generalizing c0 with
  | nil => simp
  | cons a l ih =>
    intro ch hch
    simp only [List.foldl_cons, Option.bind_some] at h
    cases hg : g a c0 with
    | none => rw [hg, foldl_none] at h; exact absurd h (by simp)
    | some c1 =>
      rw [hg] at h
      rcases List.mem_cons.mp hch with rfl | hch
      · exact ⟨c0, c1, hg⟩
      · exact ih c1 h ch hch

theorem node_sound (m : ℕ) : ∀ (fuel : ℕ) (cert : List (ℕ × ℕ)) (R C : List ℕ) (r : List (ℕ × ℕ)),
    node m fuel cert R C = some r → Dead m R C := by
  intro fuel
  induction fuel with
  | zero => intro cert R C r h; simp [node] at h
  | succ fuel ih =>
    intro cert R C r h
    match cert, h with
    | [], h => simp [node] at h
    | (v, j) :: cert, h =>
      simp only [node] at h
      split_ifs at h with hc
      · simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hc
        obtain ⟨hvR, hj⟩ := hc
        have hall := foldl_some (fun (ch : List ℕ × List ℕ) c => node m fuel c ch.1 ch.2) _ cert r h
        intro X hV hR hC
        obtain ⟨ch, hch, h1, h2⟩ := children_cover hV R C v j hR hC (hR v hvR) hj
        obtain ⟨c, r', hn⟩ := hall ch hch
        exact ih c ch.1 ch.2 r' hn X hV h1 h2

lemma nonconstB_true {m x : ℕ} (h : NonConst m x) : nonconstB m x = true := by
  obtain ⟨i, hi, j, hj, hne⟩ := h
  simp only [nonconstB, List.any_eq_true, List.mem_range, bne_iff_ne]
  exact ⟨i, hi, j, hj, hne⟩

theorem checkStart_sound {m : ℕ} {u v w : ℕ} {cert r : List (ℕ × ℕ)}
    (h : checkStart m (u, v, w) cert = some r) {X : Finset ℕ} (hV : Valid m X)
    (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X) : False := by
  have hR : ∀ s ∈ [u, v, w], s ∈ X := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> assumption
  have hC0 : ∀ x ∈ X, x ∈ C0 m := by
    intro x hx
    simp only [C0, List.mem_filter, List.mem_range]
    exact ⟨hV.lt x hx, nonconstB_true (hV.nc x hx)⟩
  exact node_sound m 50 cert [u, v, w] _ r h X hV hR (mem_pruneL hV.ff _ _ hR hC0)

lemma mem_starts {m u v w : ℕ} (hu : u < 2 ^ m) (hv : v < 2 ^ m) (hw : w < 2 ^ m)
    (h1 : startU u = true) (h2 : startV v = true) (h3 : startW w = true)
    (h4 : noFFF m u v w = true) : (u, v, w) ∈ starts m := by
  simp only [starts, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map]
  exact ⟨u, ⟨hu, h1⟩, v, ⟨hv, h2⟩, w, ⟨⟨hw, h3⟩, h4⟩, rfl⟩

end Dpt
