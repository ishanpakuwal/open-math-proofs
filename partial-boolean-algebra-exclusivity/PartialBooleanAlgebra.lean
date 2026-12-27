/-
Two conjectures on partial Boolean algebras.

Abramsky, Barbosa, "The logic of contextuality", arXiv:2011.03064, CSL 2021, Conjectures 30 and 31.

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0.

Main statements: `conjecture30_false`, `conjecture31_false`.
-/
import Mathlib
set_option linter.unusedVariables false
namespace PBA

/-- Partial Boolean algebra (Section 2.1 of the paper). The operations are only meaningful on
commeasurable pairs: the values of `and` and `or` elsewhere are junk and are never used. -/
structure PartialBA (A : Type*) where
  com : A → A → Prop
  zero : A
  one : A
  neg : A → A
  and : A → A → A
  or : A → A → A
  refl : ∀ a, com a a
  symm : ∀ a b, com a b → com b a
  /-- every set of pairwise commeasurable elements lies in a set of pairwise commeasurable elements
  that is a Boolean algebra under the restrictions of the given operations -/
  ext : ∀ S : Set A, (∀ x ∈ S, ∀ y ∈ S, com x y) → ∃ T : Set A, S ⊆ T ∧ (∀ x ∈ T, ∀ y ∈ T, com x y) ∧
    ∃ B : BooleanAlgebra T, ((B.bot : T) : A) = zero ∧ ((B.top : T) : A) = one ∧
      (∀ x : T, ((B.compl x : T) : A) = neg x) ∧ (∀ x y : T, ((B.inf x y : T) : A) = and x y) ∧
      ∀ x y : T, ((B.sup x y : T) : A) = or x y

variable {A E : Type*}

/-- `a ≤ b` -/
def PartialBA.le (P : PartialBA A) (a b : A) : Prop := P.com a b ∧ P.and a b = a

/-- exclusive elements (Definition 19) -/
def PartialBA.excl (P : PartialBA A) (a b : A) : Prop := ∃ c, P.le a c ∧ P.le b (P.neg c)

/-- logical exclusivity principle (Definition 20) -/
def PartialBA.LEP (P : PartialBA A) : Prop := ∀ a b, P.excl a b → P.com a b

/-- states (Definition 6) -/
structure PartialBA.IsState (P : PartialBA A) (ν : A → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ν x
  le_one : ∀ x, ν x ≤ 1
  zero : ν P.zero = 0
  neg : ∀ x, ν (P.neg x) = 1 - ν x
  add : ∀ x y, P.com x y → ν (P.or x y) + ν (P.and x y) = ν x + ν y

/-- probabilistic exclusivity principle for a state (Definition 23) -/
def PartialBA.PEPState (P : PartialBA A) (ν : A → ℝ) : Prop :=
  ∀ S : Finset A, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → P.excl a b) → ∑ a ∈ S, ν a ≤ 1

/-- probabilistic exclusivity principle for a partial Boolean algebra (Definition 23) -/
def PartialBA.PEP (P : PartialBA A) : Prop := ∀ ν, P.IsState ν → P.PEPState ν

/-- morphisms preserve commeasurability, and the operations where they are defined -/
structure PartialBA.IsHom (P : PartialBA A) (R : PartialBA E) (h : A → E) : Prop where
  com : ∀ a b, P.com a b → R.com (h a) (h b)
  zero : h P.zero = R.zero
  one : h P.one = R.one
  neg : ∀ a, h (P.neg a) = R.neg (h a)
  and : ∀ a b, P.com a b → h (P.and a b) = R.and (h a) (h b)
  or : ∀ a b, P.com a b → h (P.or a b) = R.or (h a) (h b)

/-! ### Partial Boolean algebras of events seen through several measurements -/

section glue
variable {Ω κ ι : Type*}

/-- `f` is an event of the measurement `q` -/
def Meas (q : Ω → κ) (f : Ω → Bool) : Prop := ∀ p p', q p = q p' → f p = f p'

lemma Meas.inf {q : Ω → κ} {f g : Ω → Bool} (hf : Meas q f) (hg : Meas q g) : Meas q (f ⊓ g) :=
  fun p p' h => by simp [hf p p' h, hg p p' h]
lemma Meas.sup {q : Ω → κ} {f g : Ω → Bool} (hf : Meas q f) (hg : Meas q g) : Meas q (f ⊔ g) :=
  fun p p' h => by simp [hf p p' h, hg p p' h]
lemma Meas.compl {q : Ω → κ} {f : Ω → Bool} (hf : Meas q f) : Meas q fᶜ :=
  fun p p' h => by simp [hf p p' h]
lemma Meas.bot (q : Ω → κ) : Meas q ⊥ := fun _ _ _ => rfl
lemma Meas.top (q : Ω → κ) : Meas q ⊤ := fun _ _ _ => rfl

/-- events of at least one of the measurements `q i` -/
abbrev Ev (q : ι → Ω → κ) := {f : Ω → Bool // ∃ i, Meas (q i) f}

/-- two events are commeasurable if one measurement decides both -/
def Com (q : ι → Ω → κ) (f g : Ω → Bool) : Prop := ∃ i, Meas (q i) f ∧ Meas (q i) g

/-- pairwise commeasurable events belong to one measurement -/
def Helly (q : ι → Ω → κ) : Prop := ∀ S : Set (Ω → Bool), (∀ f ∈ S, ∀ g ∈ S, Com q f g) → ∃ i, ∀ f ∈ S, Meas (q i) f

set_option warn.classDefReducibility false in
/-- the Boolean algebra of the events of one measurement -/
def blockBA (q : ι → Ω → κ) (i : ι) : BooleanAlgebra {x : Ev q | Meas (q i) x.1} :=
  letI : Max {x : Ev q | Meas (q i) x.1} := ⟨fun x y => ⟨⟨x.1.1 ⊔ y.1.1, i, x.2.sup y.2⟩, x.2.sup y.2⟩⟩
  letI : Min {x : Ev q | Meas (q i) x.1} := ⟨fun x y => ⟨⟨x.1.1 ⊓ y.1.1, i, x.2.inf y.2⟩, x.2.inf y.2⟩⟩
  letI : LE {x : Ev q | Meas (q i) x.1} := ⟨fun x y => x.1.1 ≤ y.1.1⟩
  letI : LT {x : Ev q | Meas (q i) x.1} := ⟨fun x y => x.1.1 < y.1.1⟩
  letI : Top {x : Ev q | Meas (q i) x.1} := ⟨⟨⟨⊤, i, Meas.top _⟩, Meas.top _⟩⟩
  letI : Bot {x : Ev q | Meas (q i) x.1} := ⟨⟨⟨⊥, i, Meas.bot _⟩, Meas.bot _⟩⟩
  letI : Compl {x : Ev q | Meas (q i) x.1} := ⟨fun x => ⟨⟨x.1.1ᶜ, i, x.2.compl⟩, x.2.compl⟩⟩
  letI : SDiff {x : Ev q | Meas (q i) x.1} :=
    ⟨fun x y => ⟨⟨x.1.1 ⊓ y.1.1ᶜ, i, x.2.inf y.2.compl⟩, x.2.inf y.2.compl⟩⟩
  letI : HImp {x : Ev q | Meas (q i) x.1} :=
    ⟨fun x y => ⟨⟨y.1.1 ⊔ x.1.1ᶜ, i, y.2.sup x.2.compl⟩, y.2.sup x.2.compl⟩⟩
  Function.Injective.booleanAlgebra (fun x : {x : Ev q | Meas (q i) x.1} => x.1.1)
    (fun _ _ h => Subtype.ext (Subtype.ext h)) Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl
    (fun _ => rfl) (fun _ _ => (sdiff_eq (α := Ω → Bool)).symm) (fun _ _ => (himp_eq (α := Ω → Bool)).symm)

open Classical in
/-- the partial Boolean algebra of the events of the measurements `q i` -/
noncomputable def glue (q : ι → Ω → κ) (i₀ : ι) (H : Helly q) : PartialBA (Ev q) where
  com x y := Com q x.1 y.1
  zero := ⟨⊥, i₀, Meas.bot _⟩
  one := ⟨⊤, i₀, Meas.top _⟩
  neg x := ⟨x.1ᶜ, x.2.imp fun _ h => h.compl⟩
  and x y := if h : Com q x.1 y.1 then ⟨x.1 ⊓ y.1, h.imp fun _ h => h.1.inf h.2⟩ else x
  or x y := if h : Com q x.1 y.1 then ⟨x.1 ⊔ y.1, h.imp fun _ h => h.1.sup h.2⟩ else x
  refl x := x.2.imp fun _ h => ⟨h, h⟩
  symm x y h := h.imp fun _ h => ⟨h.2, h.1⟩
  ext S hS := by
    obtain ⟨i, hi⟩ := H (Subtype.val '' S) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact hS x hx y hy)
    refine ⟨{x : Ev q | Meas (q i) x.1}, fun x hx => hi _ ⟨x, hx, rfl⟩, fun x hx y hy => ⟨i, hx, hy⟩,
      blockBA q i, rfl, rfl, fun _ => rfl, fun x y => ?_, fun x y => ?_⟩
    · rw [dite_eq_left ⟨i, x.2, y.2⟩]; rfl
    · rw [dite_eq_left ⟨i, x.2, y.2⟩]; rfl

variable {q : ι → Ω → κ} {i₀ : ι} {H : Helly q}

lemma glue_and {x y : Ev q} (h : Com q x.1 y.1) : ((glue q i₀ H).and x y).1 = x.1 ⊓ y.1 := by
  simp [glue, h]
lemma glue_or {x y : Ev q} (h : Com q x.1 y.1) : ((glue q i₀ H).or x y).1 = x.1 ⊔ y.1 := by
  simp [glue, h]

lemma glue_le {x y : Ev q} : (glue q i₀ H).le x y ↔ Com q x.1 y.1 ∧ x.1 ≤ y.1 := by
  constructor
  · rintro ⟨h, h2⟩
    refine ⟨h, ?_⟩
    have := congrArg Subtype.val h2
    rw [glue_and h] at this
    exact inf_eq_left.1 this
  · rintro ⟨h, h2⟩
    exact ⟨h, Subtype.ext (by rw [glue_and h]; exact inf_eq_left.2 h2)⟩

/-- exclusive events have no common point -/
lemma glue_excl_disj {x y : Ev q} (h : (glue q i₀ H).excl x y) (p : Ω) (hx : x.1 p = true) : y.1 p = false := by
  obtain ⟨c, h1, h2⟩ := h
  have h1 := (glue_le.1 h1).2 p
  have h2 : y.1 p ≤ !(c.1 p) := (glue_le.1 h2).2 p
  rw [hx] at h1
  cases hc : c.1 p <;> cases hy : y.1 p <;> first
    | rfl
    | (rw [hc] at h1; exact absurd (show (true : Bool) ≤ false from h1) (by decide))
    | (rw [hc, hy] at h2; exact absurd (show (true : Bool) ≤ false from h2) (by decide))

/-- at most one member of a set of pairwise exclusive events contains a given point -/
lemma count_le (S : Finset (Ev q)) (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (glue q i₀ H).excl a b) (p : Ω) :
    ∑ s ∈ S, (if s.1 p = true then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (S.filter fun s => s.1 p = true).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    rw [Finset.mem_filter] at ha hb
    by_contra hab
    have := glue_excl_disj (hS a ha.1 b hb.1 hab) p ha.2
    rw [hb.2] at this; exact absurd this (by decide)
  exact_mod_cast this
end glue

/-! ### First counterexample: twelve events, two measurements -/

/-- two three-outcome measurements on four points -/
def q1 : Bool → Fin 4 → Fin 3
  | false => ![0, 1, 2, 2]
  | true => ![0, 0, 1, 2]

lemma helly1 : Helly q1 := by
  intro S hS
  by_cases h0 : ∀ f ∈ S, Meas (q1 false) f
  · exact ⟨false, h0⟩
  refine ⟨true, fun g hg => ?_⟩
  push Not at h0
  obtain ⟨f, hf, hf0⟩ := h0
  obtain ⟨i, h1, h2⟩ := hS f hf g hg
  cases i
  · exact absurd h1 hf0
  · exact h2

lemma q1f (f : Fin 4 → Bool) : Meas (q1 false) f ↔ f 2 = f 3 := by
  constructor
  · intro h; exact h 2 3 rfl
  · intro h p p' hp
    fin_cases p <;> fin_cases p' <;> first | rfl | exact h | exact h.symm | exact absurd hp (by decide)

lemma q1t (f : Fin 4 → Bool) : Meas (q1 true) f ↔ f 0 = f 1 := by
  constructor
  · intro h; exact h 0 1 rfl
  · intro h p p' hp
    fin_cases p <;> fin_cases p' <;> first | rfl | exact h | exact h.symm | exact absurd hp (by decide)

noncomputable def A1 : PartialBA (Ev q1) := glue q1 false helly1

def d0 : Ev q1 := ⟨![true, false, false, false], false, (q1f _).2 rfl⟩
def d1 : Ev q1 := ⟨![false, true, false, false], false, (q1f _).2 rfl⟩
def d2 : Ev q1 := ⟨![false, false, true, false], true, (q1t _).2 rfl⟩
def d3 : Ev q1 := ⟨![false, false, false, true], true, (q1t _).2 rfl⟩
def d01 : Ev q1 := ⟨![true, true, false, false], false, (q1f _).2 rfl⟩

/-- every state of the first algebra is a probability distribution on the four points -/
lemma state1 {ν : Ev q1 → ℝ} (h : A1.IsState ν) : ν d0 + ν d1 + ν d2 + ν d3 = 1 ∧
    ∀ x : Ev q1, ν x = (if x.1 0 = true then ν d0 else 0) + (if x.1 1 = true then ν d1 else 0)
      + (if x.1 2 = true then ν d2 else 0) + (if x.1 3 = true then ν d3 else 0) := by
  have add : ∀ x y : Ev q1, Com q1 x.1 y.1 → ∀ z w : Ev q1, z.1 = x.1 ⊔ y.1 → w.1 = x.1 ⊓ y.1 →
      ν z + ν w = ν x + ν y := by
    intro x y hc z w hz hw
    have h1 := h.add x y hc
    rwa [show A1.or x y = z from Subtype.ext ((glue_or hc).trans hz.symm),
      show A1.and x y = w from Subtype.ext ((glue_and hc).trans hw.symm)] at h1
  have ng : ∀ x z : Ev q1, z.1 = x.1ᶜ → ν z = 1 - ν x := by
    intro x z hz
    rw [← h.neg x]; congr 1; exact Subtype.ext hz
  have z0 : ∀ z : Ev q1, z.1 = ⊥ → ν z = 0 := by
    intro z hz; rw [← h.zero]; congr 1; exact Subtype.ext hz
  have b : ν A1.zero = 0 := h.zero
  have e1 := add d0 d1 ⟨false, (q1f _).2 rfl, (q1f _).2 rfl⟩ d01 A1.zero (by decide) (by
    funext p; fin_cases p <;> rfl)
  have e2 := add d2 d3 ⟨true, (q1t _).2 rfl, (q1t _).2 rfl⟩ (A1.neg d01) A1.zero (by
    funext p; fin_cases p <;> rfl) (by funext p; fin_cases p <;> rfl)
  rw [ng d01 _ rfl] at e2
  refine ⟨by linarith, fun x => ?_⟩
  obtain ⟨i, hi⟩ := x.2
  have key : ∀ y : Ev q1, x.1 = y.1 → ν x = ν y := fun y hy => congrArg ν (Subtype.ext hy)
  have kn : ∀ y : Ev q1, x.1 = y.1ᶜ → ν x = 1 - ν y := fun y hy => ng y x hy
  cases i
  · rw [q1f] at hi
    rcases h0 : x.1 0 <;> rcases h1 : x.1 1 <;> rcases h2 : x.1 2 <;> rw [h2] at hi
    · rw [z0 x (by funext p; fin_cases p <;> simp [h0, h1, h2, ← hi])]; simp [← hi]
    · rw [kn d01 (by funext p; fin_cases p <;> simp [h0, h1, h2, ← hi, d01])]; simp [← hi]; linarith
    · rw [key d1 (by funext p; fin_cases p <;> simp [h0, h1, h2, ← hi, d1])]; simp [← hi]
    · rw [kn d0 (by funext p; fin_cases p <;> simp [h0, h1, h2, ← hi, d0])]; simp [← hi]; linarith
    · rw [key d0 (by funext p; fin_cases p <;> simp [h0, h1, h2, ← hi, d0])]; simp [← hi]
    · rw [kn d1 (by funext p; fin_cases p <;> simp [h0, h1, h2, ← hi, d1])]; simp [← hi]; linarith
    · rw [key d01 (by funext p; fin_cases p <;> simp [h0, h1, h2, ← hi, d01])]; simp [← hi]; linarith
    · rw [kn A1.zero (by funext p; fin_cases p <;> simp [h0, h1, h2, ← hi, A1, glue])]; simp [← hi]; linarith
  · rw [q1t] at hi
    rcases h2 : x.1 2 <;> rcases h3 : x.1 3 <;> rcases h0 : x.1 0 <;> rw [h0] at hi
    · rw [z0 x (by funext p; fin_cases p <;> simp [h0, h3, h2, ← hi])]; simp [← hi]
    · rw [key d01 (by funext p; fin_cases p <;> simp [h0, h3, h2, ← hi, d01])]; simp [← hi]; linarith
    · rw [key d3 (by funext p; fin_cases p <;> simp [h0, h3, h2, ← hi, d3])]; simp [← hi]
    · rw [kn d2 (by funext p; fin_cases p <;> simp [h0, h3, h2, ← hi, d2])]; simp [← hi]; linarith
    · rw [key d2 (by funext p; fin_cases p <;> simp [h0, h3, h2, ← hi, d2])]; simp [← hi]
    · rw [kn d3 (by funext p; fin_cases p <;> simp [h0, h3, h2, ← hi, d3])]; simp [← hi]; linarith
    · rw [kn d01 (by funext p; fin_cases p <;> simp [h0, h3, h2, ← hi, d01])]; simp [← hi]; linarith
    · rw [kn A1.zero (by funext p; fin_cases p <;> simp [h0, h3, h2, ← hi, A1, glue])]; simp [← hi]; linarith

/-- **Conjecture 30 is false.** There is a partial Boolean algebra that has a state, all of whose states
satisfy the probabilistic exclusivity principle, and that violates the logical exclusivity principle. -/
theorem conjecture30_false :
    ∃ (A : Type) (P : PartialBA A), (∃ ν, P.IsState ν) ∧ P.PEP ∧ ¬ P.LEP := by
  refine ⟨Ev q1, A1, ⟨fun x => if x.1 0 = true then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x; split_ifs <;> norm_num
  · intro x; split_ifs <;> norm_num
  · simp [A1, glue]
  · intro x
    have : (A1.neg x).1 0 = !(x.1 0) := rfl
    simp only [this]
    cases x.1 0 <;> simp
  · intro x y hxy
    have h1 : (A1.or x y).1 0 = (x.1 0 || y.1 0) := congrFun (glue_or hxy) 0
    have h2 : (A1.and x y).1 0 = (x.1 0 && y.1 0) := congrFun (glue_and hxy) 0
    simp only [h1, h2]
    cases x.1 0 <;> cases y.1 0 <;> simp
  · intro ν hν S hS
    obtain ⟨h1, h2⟩ := state1 hν
    have c := fun p => count_le (q := q1) (H := helly1) S hS p
    have m : ∀ (d : Ev q1) p, ∑ s ∈ S, (if s.1 p = true then ν d else 0) ≤ ν d := by
      intro d p
      have : ∑ s ∈ S, (if s.1 p = true then ν d else 0) = ν d * ∑ s ∈ S, (if s.1 p = true then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
      rw [this]; exact mul_le_of_le_one_right (hν.nonneg d) (c p)
    rw [Finset.sum_congr rfl fun s _ => h2 s, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith [m d0 0, m d1 1, m d2 2, m d3 3]
  · intro h
    obtain ⟨i, h1, h2⟩ := h d0 d2 ⟨d01, glue_le.2 ⟨⟨false, (q1f _).2 rfl, (q1f _).2 rfl⟩, by decide⟩,
      glue_le.2 ⟨⟨true, (q1t _).2 rfl, (q1t _).2 rfl⟩, by
        intro p; fin_cases p <;> decide⟩⟩
    cases i
    · exact absurd ((q1f _).1 h2) (by decide)
    · exact absurd ((q1t _).1 h1) (by decide)

/-! ### Second counterexample: thirty events, five measurements in a cycle -/

/-- five measurements on ten points -/
def q2 : Fin 5 → Fin 10 → Fin 4 :=
  ![![0, 0, 0, 1, 0, 0, 1, 2, 2, 3], ![0, 0, 0, 0, 1, 1, 1, 2, 2, 2], ![2, 0, 0, 0, 1, 1, 1, 1, 1, 1],
    ![2, 0, 1, 1, 0, 1, 1, 0, 1, 1], ![0, 0, 1, 2, 0, 1, 2, 0, 1, 2]]

lemma m0 {f : Fin 10 → Bool} (h : Meas (q2 0) f) :
    f 0 = f 1 ∧ f 0 = f 2 ∧ f 0 = f 4 ∧ f 0 = f 5 ∧ f 3 = f 6 ∧ f 7 = f 8 :=
  ⟨h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl⟩
lemma m1 {f : Fin 10 → Bool} (h : Meas (q2 1) f) :
    f 0 = f 1 ∧ f 0 = f 2 ∧ f 0 = f 3 ∧ f 4 = f 5 ∧ f 4 = f 6 ∧ f 7 = f 8 ∧ f 7 = f 9 :=
  ⟨h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl⟩
lemma m2 {f : Fin 10 → Bool} (h : Meas (q2 2) f) :
    f 1 = f 2 ∧ f 1 = f 3 ∧ f 4 = f 5 ∧ f 4 = f 6 ∧ f 4 = f 7 ∧ f 4 = f 8 ∧ f 4 = f 9 :=
  ⟨h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl⟩
lemma m3 {f : Fin 10 → Bool} (h : Meas (q2 3) f) :
    f 1 = f 4 ∧ f 1 = f 7 ∧ f 2 = f 3 ∧ f 2 = f 5 ∧ f 2 = f 6 ∧ f 2 = f 8 ∧ f 2 = f 9 :=
  ⟨h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl⟩
lemma m4 {f : Fin 10 → Bool} (h : Meas (q2 4) f) :
    f 0 = f 1 ∧ f 0 = f 4 ∧ f 0 = f 7 ∧ f 2 = f 5 ∧ f 2 = f 8 ∧ f 3 = f 6 ∧ f 3 = f 9 :=
  ⟨h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl, h _ _ rfl⟩

lemma const_all {f : Fin 10 → Bool} (h : ∀ p, f p = f 0) (i : Fin 5) : Meas (q2 i) f :=
  fun p p' _ => (h p).trans (h p').symm

/-- an event of two measurements that are not neighbours in the cycle is `0` or `1` -/
lemma far {f : Fin 10 → Bool} {i j : Fin 5} (hi : Meas (q2 i) f) (hj : Meas (q2 j) f)
    (hij : j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1) : ∀ p, f p = f 0 := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi hj
       first
        | (have a := m0 hi; have b := m2 hj; intro p; fin_cases p <;> grind)
        | (have a := m0 hi; have b := m3 hj; intro p; fin_cases p <;> grind)
        | (have a := m1 hi; have b := m3 hj; intro p; fin_cases p <;> grind)
        | (have a := m1 hi; have b := m4 hj; intro p; fin_cases p <;> grind)
        | (have a := m2 hi; have b := m4 hj; intro p; fin_cases p <;> grind)
        | (have a := m2 hi; have b := m0 hj; intro p; fin_cases p <;> grind)
        | (have a := m3 hi; have b := m0 hj; intro p; fin_cases p <;> grind)
        | (have a := m3 hi; have b := m1 hj; intro p; fin_cases p <;> grind)
        | (have a := m4 hi; have b := m1 hj; intro p; fin_cases p <;> grind)
        | (have a := m4 hi; have b := m2 hj; intro p; fin_cases p <;> grind))

lemma ar1 : ∀ i n : Fin 5, (n = i + 1 ∨ n = i + 1 + 1 ∨ i + 1 = n + 1) → (n = i ∨ n = i + 1 ∨ i = n + 1) →
    n ≠ i → n ≠ i + 1 → False := by decide
lemma ar2 : ∀ i k : Fin 5, (k = i ∨ k = i + 1 ∨ i = k + 1) → (k = i + 1 ∨ k = i + 1 + 1 ∨ i + 1 = k + 1) →
    k = i ∨ k = i + 1 := by decide
lemma ar3 : ∀ i k : Fin 5, (k = i ∨ k = i + 1 ∨ i = k + 1) → k ≠ i + 1 → k = i + 4 ∨ k = i + 4 + 1 := by decide

lemma helly2 : Helly q2 := by
  intro S hS
  by_cases hc : ∀ f ∈ S, ∀ p, f p = f 0
  · exact ⟨0, fun f hf => const_all (hc f hf) 0⟩
  push Not at hc
  obtain ⟨x, hx, p, hp⟩ := hc
  have nb : ∀ f, ¬ (∀ p, f p = f 0) → ∀ i j, Meas (q2 i) f → Meas (q2 j) f → j = i ∨ j = i + 1 ∨ i = j + 1 := by
    intro f hf i j hi hj
    by_contra h; push Not at h
    exact hf (far hi hj h)
  have hxn : ¬ ∀ p, x p = x 0 := fun h => hp (h p)
  by_contra hno
  push Not at hno
  have key : ∀ i, (∀ k, Meas (q2 k) x → k = i ∨ k = i + 1) → False := by
    intro i hi
    obtain ⟨y, hy, hyi⟩ := hno i
    obtain ⟨z, hz, hzi⟩ := hno (i + 1)
    have hyn : ¬ ∀ p, y p = y 0 := fun h => hyi (const_all h _)
    have hzn : ¬ ∀ p, z p = z 0 := fun h => hzi (const_all h _)
    obtain ⟨k, k1, k2⟩ := hS x hx y hy
    have k3 : Meas (q2 (i + 1)) y := by
      rcases hi k k1 with rfl | rfl
      · exact absurd k2 hyi
      · exact k2
    obtain ⟨l, l1, l2⟩ := hS x hx z hz
    have l3 : Meas (q2 i) z := by
      rcases hi l l1 with rfl | rfl
      · exact l2
      · exact absurd l2 hzi
    obtain ⟨n, n1, n2⟩ := hS y hy z hz
    have a := nb y hyn _ _ k3 n1
    have b := nb z hzn _ _ l3 n2
    have c1 : n ≠ i := fun h => hyi (h ▸ n1)
    have c2 : n ≠ i + 1 := fun h => hzi (h ▸ n2)
    exact ar1 _ _ a b c1 c2
  obtain ⟨i, hi, -⟩ := hS x hx x hx
  by_cases h1 : Meas (q2 (i + 1)) x
  · refine key i fun k hk => ?_
    have a := nb x hxn _ _ hi hk
    have b := nb x hxn _ _ h1 hk
    exact ar2 _ _ a b
  · refine key (i + 4) fun k hk => ?_
    have a := nb x hxn _ _ hi hk
    have c : k ≠ i + 1 := fun h => h1 (h ▸ hk)
    exact ar3 _ _ a c


noncomputable def A2 : PartialBA (Ev q2) := glue q2 0 helly2

/-- the event is decided by measurement 2 or 3 -/
def Mid (f : Fin 10 → Bool) : Prop := Meas (q2 2) f ∨ Meas (q2 3) f

/-- indicator as a real number -/
def ind (b : Bool) : ℝ := if b = true then 1 else 0

open Classical in
/-- the state: in measurements 2 and 3 use the points 0 and 9, in the others the points 7 and 3, each with
weight one half -/
noncomputable def nu (x : Ev q2) : ℝ :=
  if Mid x.1 then (ind (x.1 0) + ind (x.1 9)) / 2 else (ind (x.1 7) + ind (x.1 3)) / 2

lemma nu_mid {x : Ev q2} (h : Mid x.1) : nu x = (ind (x.1 0) + ind (x.1 9)) / 2 := by simp [nu, h]

lemma nu_side {x : Ev q2} {i : Fin 5} (hi : Meas (q2 i) x.1) (h2 : i ≠ 2) (h3 : i ≠ 3) :
    nu x = (ind (x.1 7) + ind (x.1 3)) / 2 := by
  by_cases h : Mid x.1
  · rw [nu_mid h]
    have cst : (∀ p, x.1 p = x.1 0) → (ind (x.1 0) + ind (x.1 9)) / 2 = (ind (x.1 7) + ind (x.1 3)) / 2 := by
      intro hh; rw [hh 9, hh 7, hh 3]
    rcases h with h | h
    · fin_cases i
      · exact cst (far hi h (by decide))
      · have a := m1 hi; have b := m2 h
        rw [show x.1 0 = x.1 3 from a.2.2.1, show x.1 9 = x.1 7 from a.2.2.2.2.2.2.symm, add_comm]
      · exact absurd rfl h2
      · exact absurd rfl h3
      · exact cst (far hi h (by decide))
    · fin_cases i
      · exact cst (far hi h (by decide))
      · exact cst (far hi h (by decide))
      · exact absurd rfl h2
      · exact absurd rfl h3
      · have a := m4 hi
        rw [show x.1 0 = x.1 7 from a.2.2.1, show x.1 9 = x.1 3 from a.2.2.2.2.2.2.symm]
  · simp [nu, h]

lemma ind_not (b : Bool) : ind (!b) = 1 - ind b := by cases b <;> simp [ind]
lemma ind_add (a b : Bool) : ind (a || b) + ind (a && b) = ind a + ind b := by
  cases a <;> cases b <;> simp [ind]
lemma ind_nonneg (a : Bool) : 0 ≤ ind a := by cases a <;> simp [ind]
lemma ind_le (a : Bool) : ind a ≤ 1 := by cases a <;> simp [ind]

lemma nu_state : A2.IsState nu := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, fun x => ?_, fun x y hxy => ?_⟩
  · unfold nu; split_ifs <;> linarith [ind_nonneg (x.1 0), ind_nonneg (x.1 9), ind_nonneg (x.1 7), ind_nonneg (x.1 3)]
  · unfold nu; split_ifs <;> linarith [ind_le (x.1 0), ind_le (x.1 9), ind_le (x.1 7), ind_le (x.1 3)]
  · rw [nu_mid (x := A2.zero) (Or.inl (Meas.bot _))]; simp [A2, glue, ind]
  · obtain ⟨i, hi⟩ := x.2
    have e : ∀ p, (A2.neg x).1 p = !(x.1 p) := fun _ => rfl
    have hn : Meas (q2 i) (A2.neg x).1 := hi.compl
    by_cases h2 : i = 2
    · subst h2; rw [nu_mid (Or.inl hi), nu_mid (Or.inl hn), e, e, ind_not, ind_not]; ring
    by_cases h3 : i = 3
    · subst h3; rw [nu_mid (Or.inr hi), nu_mid (Or.inr hn), e, e, ind_not, ind_not]; ring
    rw [nu_side hi h2 h3, nu_side hn h2 h3, e, e, ind_not, ind_not]; ring
  · obtain ⟨i, hx, hy⟩ := id hxy
    have e : ∀ p, (A2.or x y).1 p = (x.1 p || y.1 p) := fun p => congrFun (glue_or hxy) p
    have e' : ∀ p, (A2.and x y).1 p = (x.1 p && y.1 p) := fun p => congrFun (glue_and hxy) p
    have ho : Meas (q2 i) (A2.or x y).1 := by rw [show (A2.or x y).1 = _ from glue_or hxy]; exact hx.sup hy
    have ha : Meas (q2 i) (A2.and x y).1 := by rw [show (A2.and x y).1 = _ from glue_and hxy]; exact hx.inf hy
    by_cases h2 : i = 2
    · subst h2
      rw [nu_mid (Or.inl hx), nu_mid (Or.inl hy), nu_mid (Or.inl ho), nu_mid (Or.inl ha), e, e, e', e']
      linarith [ind_add (x.1 0) (y.1 0), ind_add (x.1 9) (y.1 9)]
    by_cases h3 : i = 3
    · subst h3
      rw [nu_mid (Or.inr hx), nu_mid (Or.inr hy), nu_mid (Or.inr ho), nu_mid (Or.inr ha), e, e, e', e']
      linarith [ind_add (x.1 0) (y.1 0), ind_add (x.1 9) (y.1 9)]
    rw [nu_side hx h2 h3, nu_side hy h2 h3, nu_side ho h2 h3, nu_side ha h2 h3, e, e, e', e']
    linarith [ind_add (x.1 7) (y.1 7), ind_add (x.1 3) (y.1 3)]

set_option maxHeartbeats 4000000 in
/-- the relations between exclusive events of the two kinds -/
lemma excl_rel {f g : Ev q2} (h : A2.excl f g) (hf : ¬ Mid f.1) (hg : Mid g.1) :
    (g.1 9 = true → f.1 7 = false ∧ f.1 3 = false) ∧
    (g.1 0 = true → g.1 3 = false → g.1 7 = false → (f.1 7 = true → f.1 9 = true) ∧ (f.1 3 = true → f.1 9 = true) ∧ ¬ (f.1 7 = true ∧ f.1 3 = true)) := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨⟨i, fi, ei⟩, le1⟩ := glue_le.1 h1
  obtain ⟨⟨j, gj, ej⟩, le2⟩ := glue_le.1 h2
  have ej : Meas (q2 j) e.1 := by have := ej.compl; rwa [show (A2.neg e).1ᶜ = e.1 from compl_compl _] at this
  have l1 : ∀ p, f.1 p = true → e.1 p = true := by
    intro p hp; have := le1 p; rw [hp] at this
    cases hc : e.1 p
    · rw [hc] at this; exact absurd (show (true : Bool) ≤ false from this) (by decide)
    · rfl
  have l2 : ∀ p, g.1 p = true → e.1 p = false := by
    intro p hp; have : g.1 p ≤ !(e.1 p) := le2 p
    rw [hp] at this
    cases hc : e.1 p
    · rfl
    · rw [hc] at this; exact absurd (show (true : Bool) ≤ false from this) (by decide)
  have i2 : i ≠ 2 := by rintro rfl; exact hf (Or.inl fi)
  have i3 : i ≠ 3 := by rintro rfl; exact hf (Or.inr fi)
  have n1 : i = 1 → f.1 4 ≠ f.1 7 := by
    rintro rfl h
    refine hf (Or.inl fun p p' hp => ?_)
    have a := m1 fi
    fin_cases p <;> fin_cases p' <;> first | exact absurd hp (by decide) | rfl | grind
  have n4 : i = 4 → f.1 2 ≠ f.1 3 := by
    rintro rfl h
    refine hf (Or.inr fun p p' hp => ?_)
    have a := m4 fi
    fin_cases p <;> fin_cases p' <;> first | exact absurd hp (by decide) | rfl | grind
  have a0 := l1 0; have a1 := l1 1; have a2 := l1 2; have a3 := l1 3; have a4 := l1 4
  have a5 := l1 5; have a6 := l1 6; have a7 := l1 7; have a8 := l1 8; have a9 := l1 9
  have b0 := l2 0; have b1 := l2 1; have b2 := l2 2; have b3 := l2 3; have b4 := l2 4
  have b5 := l2 5; have b6 := l2 6; have b7 := l2 7; have b8 := l2 8; have b9 := l2 9
  clear l1 l2 le1 le2 h1 h2 hf
  have hi : i = 0 ∨ i = 1 ∨ i = 4 := by revert i2 i3; clear * -; revert i; decide
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by clear * -; revert j; decide
  rcases hg with hg | hg
  · have g2 := m2 hg
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl
    · have x1 := m0 fi; have x2 := m0 ei; have x3 := m0 gj; grind
    · have x1 := m0 fi; have x2 := m0 ei; have x3 := m1 gj; have x4 := m1 ej; grind
    · have x1 := m0 fi; have x2 := m0 ei; have x4 := m2 ej; grind
    · have x1 := m0 fi; have x2 := m0 ei; have x3 := m3 gj; have x4 := m3 ej; grind
    · have x1 := m0 fi; have x2 := m0 ei; have x3 := m4 gj; have x4 := m4 ej; grind
    · have x1 := m1 fi; have x2 := m1 ei; have x3 := m0 gj; have x4 := m0 ej; grind
    · have x1 := m1 fi; have x2 := m1 ei; have x3 := m1 gj; have := n1 rfl; grind
    · have x1 := m1 fi; have x2 := m1 ei; have x4 := m2 ej; have := n1 rfl; grind
    · have x1 := m1 fi; have x2 := m1 ei; have x3 := m3 gj; have x4 := m3 ej; grind
    · have x1 := m1 fi; have x2 := m1 ei; have x3 := m4 gj; have x4 := m4 ej; grind
    · have x1 := m4 fi; have x2 := m4 ei; have x3 := m0 gj; have x4 := m0 ej; grind
    · have x1 := m4 fi; have x2 := m4 ei; have x3 := m1 gj; have x4 := m1 ej; grind
    · have x1 := m4 fi; have x2 := m4 ei; have x4 := m2 ej; grind
    · have x1 := m4 fi; have x2 := m4 ei; have x3 := m3 gj; have x4 := m3 ej; have := n4 rfl; grind
    · have x1 := m4 fi; have x2 := m4 ei; have x3 := m4 gj; have := n4 rfl; grind
  · have g3 := m3 hg
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl
    · have x1 := m0 fi; have x2 := m0 ei; have x3 := m0 gj; grind
    · have x1 := m0 fi; have x2 := m0 ei; have x3 := m1 gj; have x4 := m1 ej; grind
    · have x1 := m0 fi; have x2 := m0 ei; have x3 := m2 gj; have x4 := m2 ej; grind
    · have x1 := m0 fi; have x2 := m0 ei; have x4 := m3 ej; grind
    · have x1 := m0 fi; have x2 := m0 ei; have x3 := m4 gj; have x4 := m4 ej; grind
    · have x1 := m1 fi; have x2 := m1 ei; have x3 := m0 gj; have x4 := m0 ej; grind
    · have x1 := m1 fi; have x2 := m1 ei; have x3 := m1 gj; have := n1 rfl; grind
    · have x1 := m1 fi; have x2 := m1 ei; have x3 := m2 gj; have x4 := m2 ej; have := n1 rfl; grind
    · have x1 := m1 fi; have x2 := m1 ei; have x4 := m3 ej; grind
    · have x1 := m1 fi; have x2 := m1 ei; have x3 := m4 gj; have x4 := m4 ej; grind
    · have x1 := m4 fi; have x2 := m4 ei; have x3 := m0 gj; have x4 := m0 ej; grind
    · have x1 := m4 fi; have x2 := m4 ei; have x3 := m1 gj; have x4 := m1 ej; grind
    · have x1 := m4 fi; have x2 := m4 ei; have x3 := m2 gj; have x4 := m2 ej; grind
    · have x1 := m4 fi; have x2 := m4 ei; have x4 := m3 ej; have := n4 rfl; grind
    · have x1 := m4 fi; have x2 := m4 ei; have x3 := m4 gj; have := n4 rfl; grind

lemma ind3 (u v w : Bool) (h1 : u = true → w = true) (h2 : v = true → w = true) (h3 : ¬ (u = true ∧ v = true)) :
    ind u + ind v ≤ ind w := by
  cases u <;> cases v <;> cases w <;> simp_all [ind]

open Classical in
lemma nu_pep : A2.PEPState nu := by
  intro S hS
  have c : ∀ (T : Finset (Ev q2)), T ⊆ S → ∀ p, ∑ s ∈ T, ind (s.1 p) ≤ 1 := fun T hT p =>
    count_le (q := q2) (H := helly2) T (fun a ha b hb => hS a (hT ha) b (hT hb)) p
  set M := S.filter fun s => Mid s.1 with hM
  set N := S.filter fun s => ¬ Mid s.1 with hN
  have cM := c M (Finset.filter_subset _ _)
  have cN := c N (Finset.filter_subset _ _)
  have hsum : ∑ s ∈ S, nu s = (∑ s ∈ M, ind (s.1 0) + ∑ s ∈ M, ind (s.1 9)) / 2
      + (∑ s ∈ N, ind (s.1 7) + ∑ s ∈ N, ind (s.1 3)) / 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun s => Mid s.1), ← hM, ← hN, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    congr 1
    · exact Finset.sum_congr rfl fun s hs => nu_mid (Finset.mem_filter.1 hs).2
    · exact Finset.sum_congr rfl fun s hs => by simp [nu, (Finset.mem_filter.1 hs).2]
  have rel : ∀ f ∈ N, ∀ g ∈ M, _ := fun f hf g hg =>
    excl_rel (hS f (Finset.mem_filter.1 hf).1 g (Finset.mem_filter.1 hg).1
      (by rintro rfl; exact (Finset.mem_filter.1 hf).2 (Finset.mem_filter.1 hg).2))
      (Finset.mem_filter.1 hf).2 (Finset.mem_filter.1 hg).2
  have z : ∀ (T : Finset (Ev q2)) p, (∀ s ∈ T, s.1 p = false) → ∑ s ∈ T, ind (s.1 p) = 0 := fun T p h =>
    Finset.sum_eq_zero fun s hs => by simp [ind, h s hs]
  rw [hsum]
  by_cases h9 : ∃ g ∈ M, g.1 9 = true
  · obtain ⟨g, hg, g9⟩ := h9
    have e1 := z N 7 fun f hf => ((rel f hf g hg).1 g9).1
    have e2 := z N 3 fun f hf => ((rel f hf g hg).1 g9).2
    linarith [cM 0, cM 9]
  push Not at h9
  have e9 := z M 9 fun s hs => by simpa using h9 s hs
  by_cases h0 : ∃ g ∈ M, g.1 0 = true
  · obtain ⟨g, hg, g0⟩ := h0
    have dj : ∀ p, g.1 p = true → ∑ s ∈ N, ind (s.1 p) = 0 := fun p hp => z N p fun f hf =>
      glue_excl_disj (hS g (Finset.mem_filter.1 hg).1 f (Finset.mem_filter.1 hf).1
        (by rintro rfl; exact (Finset.mem_filter.1 hf).2 (Finset.mem_filter.1 hg).2)) p hp
    cases g3 : g.1 3 with
    | true => linarith [cN 7, cM 0, dj 3 g3]
    | false =>
    cases g7 : g.1 7 with
    | true => linarith [cN 3, cM 0, dj 7 g7]
    | false =>
    -- every member of `N` that contains 7 or 3 contains 9, and no member contains both
    have both : ∀ f ∈ N, ind (f.1 7) + ind (f.1 3) ≤ ind (f.1 9) := by
      intro f hf
      have r := (rel f hf g hg).2 g0 g3 g7
      exact ind3 _ _ _ r.1 r.2.1 r.2.2
    have := Finset.sum_le_sum both
    rw [Finset.sum_add_distrib] at this
    linarith [cN 9, cM 0]
  · push Not at h0
    have e0 := z M 0 fun s hs => by simpa using h0 s hs
    linarith [cN 7, cN 3]

/-! consequences of commeasurability in an arbitrary partial Boolean algebra -/

lemma com_excl {R : PartialBA E} {x y z : E} (h1 : R.com x z) (h2 : R.com y z) (h3 : R.com x y)
    (h4 : R.and x z = x) (h5 : R.and y (R.neg z) = y) : R.and x y = R.zero := by
  obtain ⟨T, hT, -, B, b0, b1, bn, bi, bs⟩ := R.ext {x, y, z} (by
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) <;> first | exact R.refl _ | assumption | (apply R.symm; assumption))
  let _ := B
  let x' : T := ⟨x, hT (by simp)⟩
  let y' : T := ⟨y, hT (by simp)⟩
  let z' : T := ⟨z, hT (by simp)⟩
  have e1 : x' ⊓ z' = x' := Subtype.ext ((bi x' z').trans h4)
  have e2 : y' ⊓ z'ᶜ = y' := Subtype.ext ((bi y' z'ᶜ).trans (by rw [show ((z'ᶜ : T) : E) = R.neg z from bn z']; exact h5))
  have e3 : x' ⊓ y' = ⊥ := by
    rw [← e1, ← e2]
    calc x' ⊓ z' ⊓ (y' ⊓ z'ᶜ) = x' ⊓ y' ⊓ (z' ⊓ z'ᶜ) := by ac_rfl
      _ = ⊥ := by simp
  exact (bi x' y').symm.trans ((congrArg Subtype.val e3).trans b0)

lemma or_excl {R : PartialBA E} {x y w : E} (h1 : R.com x y) (h2 : R.com x w) (h3 : R.com y w)
    (h4 : R.and x w = R.zero) (h5 : R.and y w = R.zero) :
    R.com (R.or x y) w ∧ R.and (R.or x y) w = R.zero := by
  obtain ⟨T, hT, hc, B, b0, b1, bn, bi, bs⟩ := R.ext {x, y, w} (by
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) <;> first | exact R.refl _ | assumption | (apply R.symm; assumption))
  let _ := B
  let x' : T := ⟨x, hT (by simp)⟩
  let y' : T := ⟨y, hT (by simp)⟩
  let w' : T := ⟨w, hT (by simp)⟩
  have hs : ((x' ⊔ y' : T) : E) = R.or x y := bs x' y'
  have e1 : x' ⊓ w' = ⊥ := Subtype.ext ((bi x' w').trans (h4.trans b0.symm))
  have e2 : y' ⊓ w' = ⊥ := Subtype.ext ((bi y' w').trans (h5.trans b0.symm))
  have e3 : (x' ⊔ y') ⊓ w' = ⊥ := by rw [inf_sup_right, e1, e2, sup_bot_eq]
  refine ⟨hs ▸ hc _ (x' ⊔ y').2 _ w'.2, ?_⟩
  rw [← hs]
  exact (bi (x' ⊔ y') w').symm.trans ((congrArg Subtype.val e3).trans b0)

/-- the events `a`, `b`, `c` and the witnesses `c₁`, `c₂` -/
def ea : Ev q2 := ⟨![false, false, false, false, false, false, false, true, true, true], 0, by unfold Meas; decide⟩
def eb : Ev q2 := ⟨![false, false, false, true, false, false, true, false, false, true], 0, by unfold Meas; decide⟩
def ec : Ev q2 := ⟨![true, false, false, false, false, false, false, false, false, false], 2, by unfold Meas; decide⟩
def w1 : Ev q2 := ⟨![false, false, false, false, true, true, true, true, true, true], 1, by unfold Meas; decide⟩
def w2 : Ev q2 := ⟨![false, false, true, true, false, true, true, false, true, true], 4, by unfold Meas; decide⟩

/-- **Conjecture 31 is false.** There are a partial Boolean algebra `A` and a state `ν` on it that satisfies
the probabilistic exclusivity principle, such that `ν` is not of the form `ν̂ ∘ h` for any morphism `h` from
`A` to any partial Boolean algebra in which the images of exclusive elements are commeasurable, and any
state `ν̂` there. In particular `ν` does not factor through `η : A → A[⊥]`. -/
theorem conjecture31_false :
    ∃ (A : Type) (P : PartialBA A) (ν : A → ℝ), P.IsState ν ∧ P.PEPState ν ∧
      ∀ (E : Type*) (R : PartialBA E) (h : A → E), P.IsHom R h →
        (∀ a b, P.excl a b → R.com (h a) (h b)) → ¬ ∃ μ : E → ℝ, R.IsState μ ∧ ∀ x, ν x = μ (h x) := by
  refine ⟨Ev q2, A2, nu, nu_state, nu_pep, fun E R h hh hex => ?_⟩
  rintro ⟨μ, hμ, hf⟩
  have cab : A2.com ea eb := ⟨0, by unfold Meas; decide, by unfold Meas; decide⟩
  have l1 : A2.le ea w1 := glue_le.2 ⟨⟨1, by unfold Meas; decide, by unfold Meas; decide⟩, by intro p; revert p; decide⟩
  have l2 : A2.le ec (A2.neg w1) :=
    glue_le.2 ⟨⟨2, by unfold Meas; decide, Meas.compl (by unfold Meas; decide)⟩, by intro p; fin_cases p <;> decide⟩
  have l3 : A2.le eb w2 := glue_le.2 ⟨⟨4, by unfold Meas; decide, by unfold Meas; decide⟩, by intro p; revert p; decide⟩
  have l4 : A2.le ec (A2.neg w2) :=
    glue_le.2 ⟨⟨3, by unfold Meas; decide, Meas.compl (by unfold Meas; decide)⟩, by intro p; fin_cases p <;> decide⟩
  have cc1 : A2.com ec w1 := ⟨2, by unfold Meas; decide, by unfold Meas; decide⟩
  have cc2 : A2.com ec w2 := ⟨3, by unfold Meas; decide, by unfold Meas; decide⟩
  have hac : R.com (h ea) (h ec) := hex _ _ ⟨w1, l1, l2⟩
  have hbc : R.com (h eb) (h ec) := hex _ _ ⟨w2, l3, l4⟩
  have x1 : R.and (h ea) (h ec) = R.zero := com_excl (hh.com _ _ l1.1) (hh.com _ _ cc1) hac
    (by rw [← hh.and _ _ l1.1, l1.2]) (by rw [← hh.neg, ← hh.and _ _ l2.1, l2.2])
  have x2 : R.and (h eb) (h ec) = R.zero := com_excl (hh.com _ _ l3.1) (hh.com _ _ cc2) hbc
    (by rw [← hh.and _ _ l3.1, l3.2]) (by rw [← hh.neg, ← hh.and _ _ l4.1, l4.2])
  obtain ⟨y1, y2⟩ := or_excl (hh.com _ _ cab) hac hbc x1 x2
  have s1 := hμ.add _ _ y1
  rw [y2, hμ.zero, ← hh.or _ _ cab, ← hf, ← hf] at s1
  have s2 := hμ.le_one (R.or (h (A2.or ea eb)) (h ec))
  have v1 : nu ec = 1 / 2 := by
    rw [nu_mid (Or.inl (by unfold Meas; decide))]
    simp [ec, ind]
  have v2 : nu (A2.or ea eb) = 1 := by
    have hor : (A2.or ea eb).1 = ea.1 ⊔ eb.1 := glue_or cab
    have hm : Meas (q2 0) (A2.or ea eb).1 := by
      rw [hor]; exact Meas.sup (by unfold Meas; decide) (by unfold Meas; decide)
    rw [nu_side hm (by decide) (by decide), hor]
    simp [ea, eb, ind]
  linarith

/-- `(R, η)` is an extension of `P` by the relation `⊥`, as in Theorem 1 of the paper (with `} = ⊥`): `η` is a
morphism that makes exclusive elements commeasurable, and every other such morphism factors uniquely through
it. `A[⊥]` with its map `η` is such an extension. -/
def IsExclExt (P : PartialBA A) (R : PartialBA E) (η : A → E) : Prop :=
  P.IsHom R η ∧ (∀ a b, P.excl a b → R.com (η a) (η b)) ∧
    ∀ (B : Type) (Q : PartialBA B) (h : A → B), P.IsHom Q h → (∀ a b, P.excl a b → Q.com (h a) (h b)) →
      ∃! g : E → B, R.IsHom Q g ∧ ∀ x, h x = g (η x)

/-- **Conjecture 31 is false**, stated literally: for every extension `η : A → A[⊥]` of `A` by `⊥` in the
sense of Theorem 1 of the paper, the state `ν` (which satisfies PEP) is not `ν̂ ∘ η` for any state `ν̂` of
`A[⊥]`. Only the first two clauses of the universal property are used. -/
theorem conjecture31_false_literal :
    ∃ (A : Type) (P : PartialBA A) (ν : A → ℝ), P.IsState ν ∧ P.PEPState ν ∧
      ∀ (E : Type) (R : PartialBA E) (η : A → E), IsExclExt P R η →
        ¬ ∃ ν' : E → ℝ, R.IsState ν' ∧ ∀ x, ν x = ν' (η x) := by
  obtain ⟨A, P, ν, h1, h2, h3⟩ := conjecture31_false
  exact ⟨A, P, ν, h1, h2, fun E R η hη => h3 E R η hη.1 hη.2.1⟩

end PBA
#print axioms PBA.conjecture30_false
#print axioms PBA.conjecture31_false
#print axioms PBA.conjecture31_false_literal
