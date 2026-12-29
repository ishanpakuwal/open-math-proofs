import Mathlib

/-!
# A strongly regular semilattice without the ideal-extension property

Barg, Felix, Firer and Spreafico, *Linear codes on posets with extension property*,
Discrete Math. 317 (2014), arXiv:1304.2263, end of Section 2.1, conjecture that
strongly regular semilattices satisfy the IE property. The poset below (the Fano plane
with a bottom element) is a strongly regular meet semilattice, with distinct pairs in
condition (r2), but it does not have the IE property.

Element 0 is the bottom, 1..7 are points, 8..14 are lines. The point 1+a lies on the
line 8+i exactly when a ≡ i, i+1 or i+3 (mod 7).
-/

namespace FanoSemilattice

abbrev E := Fin 15

def isPoint (x : E) : Bool := 1 ≤ x.val && x.val ≤ 7
def isLine (x : E) : Bool := 8 ≤ x.val

def inc (p l : E) : Bool :=
  isPoint p && isLine l &&
    (p.val - 1 == (l.val - 8) % 7 || p.val - 1 == (l.val - 8 + 1) % 7 ||
      p.val - 1 == (l.val - 8 + 3) % 7)

/-- The order: `le x y` means x ⪯ y. -/
def le (x y : E) : Bool := x == y || x.val == 0 || inc x y

/-- The rank (length) function. -/
def rk (x : E) : ℕ := if x.val = 0 then 0 else if x.val ≤ 7 then 1 else 2

/-! ## A partial order, graded, with all maximal elements of top rank -/
theorem le_refl' : ∀ x, le x x = true := by decide
theorem le_antisymm' : ∀ x y, le x y = true → le y x = true → x = y := by decide
theorem le_trans' : ∀ x y z, le x y = true → le y z = true → le x z = true := by decide

/-- the bottom element has rank 0 and lies below everything. -/
theorem bot : rk 0 = 0 ∧ ∀ x, le 0 x = true := by decide

/-- Rank is a length function: strict relations raise rank, and every strict relation
x < y passes through an element of rank `rk x + 1`. -/
theorem rank_strict : ∀ x y, le x y = true → x ≠ y → rk x < rk y := by decide
theorem rank_cover : ∀ x y, le x y = true → x ≠ y →
    ∃ u, le x u = true ∧ le u y = true ∧ rk u = rk x + 1 := by decide

/-- Every element lies below an element of the top rank 2. -/
theorem below_top : ∀ x, ∃ y, rk y = 2 ∧ le x y = true := by decide

/-! ## A meet semilattice -/

def isMeet (x y z : E) : Prop :=
  le z x = true ∧ le z y = true ∧ ∀ w, le w x = true → le w y = true → le w z = true

instance (x y z : E) : Decidable (isMeet x y z) := by unfold isMeet; infer_instance

theorem meet_unique : ∀ x y z z' : E, isMeet x y z → isMeet x y z' → z = z' := by decide

/-- an explicit meet. -/
def meet (x y : E) : E := ((List.finRange 15).filter (fun z => decide (isMeet x y z))).headD 0

theorem meet_spec : ∀ x y, isMeet x y (meet x y) := by decide

/-! ## Delsarte's regularity conditions (top rank m = 2) -/

def cntBetween (z y : E) (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : E => rk u = s ∧ le z u = true ∧ le u y = true)).card
def cntBelow (u : E) (r : ℕ) : ℕ :=
  (Finset.univ.filter (fun z : E => rk z = r ∧ le z u = true)).card
/-- Delsarte's count: pairs (b, z) ∈ X_s × X_m with b ⪯ z, b ⪯ y, a ⪯ z. -/
def cntPi (a y : E) (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : E × E =>
    rk p.1 = s ∧ rk p.2 = 2 ∧ le p.1 p.2 = true ∧ le p.1 y = true ∧ le a p.2 = true)).card
/-- The same count as printed in the paper (without b ⪯ y). -/
def cntPi' (a : E) (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : E × E =>
    rk p.1 = s ∧ rk p.2 = 2 ∧ le p.1 p.2 = true ∧ le a p.2 = true)).card

/-- representatives: an element of each rank, and pairs (a, y), y a line, for each (rk a, rk (a ∧ y)). -/
def repR : ℕ → E | 0 => 0 | 1 => 1 | _ => 8
def repA : ℕ → ℕ → E | 0, _ => 0 | 1, 1 => 1 | 1, _ => 3 | 2, 2 => 8 | _, _ => 9
-- line 8 contains points 1, 2, 4; point 3 is off it; line 9 meets line 8 in point 2.

def μ (r s : ℕ) : ℕ := cntBetween (repR r) 8 s
def ν (s r : ℕ) : ℕ := cntBelow (repR s) r
def π (r j s : ℕ) : ℕ := cntPi (repA r j) 8 s
def π' (r s : ℕ) : ℕ := cntPi' (repR r) s

theorem regular1 : ∀ y z : E, ∀ s : Fin 3, rk y = 2 → le z y = true →
    cntBetween z y s = μ (rk z) s := by decide
theorem regular2 : ∀ u : E, ∀ r : Fin 3, cntBelow u r = ν (rk u) r := by decide
theorem regular3 : ∀ a y : E, ∀ s : Fin 3, rk y = 2 →
    cntPi a y s = π (rk a) (rk (meet a y)) s := by decide
theorem regular3' : ∀ a : E, ∀ s : Fin 3, cntPi' a s = π' (rk a) s := by decide

/-! ## Strong regularity (r1), (r2) -/

def cntAbove (z : E) (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : E => rk u = s ∧ le z u = true)).card

/-- x is a minimal upper bound of a and b (the set a ∨ b of the paper). -/
def minUB (a b x : E) : Prop :=
  le a x = true ∧ le b x = true ∧ ∀ y, le a y = true → le b y = true → le y x = true → y = x
instance (a b x : E) : Decidable (minUB a b x) := by unfold minUB; infer_instance


/-- The paper's definition of a ∨ b: x ⪰ a, b, and x covers-or-equals a and b in the sense
that a < y ⪯ x forces y = x (and the same for b). -/
def joinP (a b x : E) : Prop :=
  le a x = true ∧ le b x = true ∧ (∀ y, a ≠ y → le a y = true → le y x = true → y = x) ∧
    (∀ y, b ≠ y → le b y = true → le y x = true → y = x)
instance (a b x : E) : Decidable (joinP a b x) := by unfold joinP; infer_instance

/-- For distinct elements of the same rank, the paper's a ∨ b equals the set of minimal
common upper bounds used below. -/
theorem joinP_iff_minUB : ∀ a b x : E, a ≠ b → rk a = rk b → (joinP a b x ↔ minUB a b x) := by
  decide

def cntAboveJoin (a b : E) (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : E => rk u = s ∧ ∀ x, minUB a b x → le x u = true)).card
def cntAboveJoin' (a b : E) (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : E => rk u = s ∧ ∃ x, minUB a b x ∧ le x u = true)).card

def νbar (r s : ℕ) : ℕ := cntAbove (repR r) s
def ρ (s : ℕ) : ℕ := cntAboveJoin 1 2 s

theorem r1 : ∀ z : E, ∀ s : Fin 3, cntAbove z s = νbar (rk z) s := by decide

/-- (r2) for distinct pairs: whenever a ∨ b ≠ ∅, the count depends only on s (and on the
rank r, which is 1 here: only pairs of distinct points have a common upper bound). -/
theorem r2 : ∀ a b : E, a ≠ b → rk a = rk b → (∃ x, minUB a b x) →
    rk a = 1 ∧ ∀ s : Fin 3, cntAboveJoin a b s = ρ s ∧ cntAboveJoin' a b s = ρ s := by decide

/-! ## The IE property fails -/

def IsIdeal (I : Finset E) : Prop := ∀ x ∈ I, ∀ y, le y x = true → y ∈ I

/-- Two subsets are isomorphic as induced subposets. -/
def Iso (I J : Finset E) : Prop :=
  ∃ f : E → E, Set.BijOn f I J ∧ ∀ x ∈ I, ∀ y ∈ I, le x y = le (f x) (f y)

/-- An automorphism of the poset. -/
def IsAut (σ : E ≃ E) : Prop := ∀ x y, le (σ x) (σ y) = le x y

def I₁ : Finset E := {0, 1, 2, 4}   -- bottom and three collinear points (on line 8)
def J₁ : Finset E := {0, 1, 2, 3}   -- bottom and three non-collinear points

theorem I₁_ideal : IsIdeal I₁ := by unfold IsIdeal; decide
theorem J₁_ideal : IsIdeal J₁ := by unfold IsIdeal; decide

theorem iso : Iso I₁ J₁ := by
  refine ⟨fun x => if x = 4 then 3 else x, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx; simp only [I₁, J₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢; rcases hx with h | h | h | h <;> subst h <;> decide
    · intro x hx y hy hxy
      simp only [I₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with h | h | h | h <;> rcases hy with h' | h' | h' | h' <;> subst h h' <;>
        first | rfl | (exact absurd hxy (by decide))
    · intro y hy
      simp only [I₁, J₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_image] at hy ⊢
      rcases hy with h | h | h | h <;> subst h
      · exact ⟨0, by simp, by decide⟩
      · exact ⟨1, by simp, by decide⟩
      · exact ⟨2, by simp, by decide⟩
      · exact ⟨4, by simp, by decide⟩
  · intro x hx y hy
    simp only [I₁, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with h | h | h | h <;> rcases hy with h' | h' | h' | h' <;> subst h h' <;> decide

/-- no element lies above the points 1, 2 and 3. -/
theorem no_common_line : ∀ z : E, ¬ (le 1 z = true ∧ le 2 z = true ∧ le 3 z = true) := by decide

theorem no_aut : ¬ ∃ σ : E ≃ E, IsAut σ ∧ I₁.image σ = J₁ := by
  rintro ⟨σ, hσ, himg⟩
  have hmem : ∀ x ∈ I₁, σ x ∈ J₁ := fun x hx => himg ▸ Finset.mem_image_of_mem σ hx
  -- every element of J₁ is the image of an element of I₁, and every element of I₁ is ⪯ 8
  have hup : ∀ y ∈ J₁, le y (σ 8) = true := by
    intro y hy
    rw [← himg] at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [hσ]
    simp only [I₁, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h <;> subst h <;> decide
  exact no_common_line (σ 8) ⟨hup 1 (by decide), hup 2 (by decide), hup 3 (by decide)⟩

/-- **Main theorem.** The poset is a strongly regular meet semilattice (conditions above)
but does not have the IE property: two isomorphic ideals lie in different orbits of
the automorphism group. -/
theorem not_IE : ∃ I J : Finset E, IsIdeal I ∧ IsIdeal J ∧ Iso I J ∧
    ¬ ∃ σ : E ≃ E, IsAut σ ∧ I.image σ = J :=
  ⟨I₁, J₁, I₁_ideal, J₁_ideal, iso, no_aut⟩

end FanoSemilattice

#print axioms FanoSemilattice.not_IE
#print axioms FanoSemilattice.regular3
#print axioms FanoSemilattice.r2
