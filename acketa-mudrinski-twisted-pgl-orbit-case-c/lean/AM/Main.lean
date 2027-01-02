import Mathlib

/-!
# Acketa–Mudrinski (CMUC 37 (1996)), Open problem 1: Case (c) occurs for q = 3, k = 5

GF(9) = GF(3)(i), i² = -1, elements `(a, b) = a + b i`. The projective line is `Option F`
(`none` = ∞). Following §1.2 of the paper:
* PGL(2,9) acts by x ↦ (ax+b)/(cx+d), ad − bc ≠ 0;
* PSL(2,9) = the maps with ad − bc a non-zero square;
* TW(2,9) = the square-determinant maps together with x ↦ (a x^q + b)/(c x^q + d),
  ad − bc a non-square (q = 3, so x^q = x³ is the Frobenius map a + bi ↦ a − bi).
We let the matrices run over all invertible 2 × 2 matrices whose first non-zero entry is 1
(one representative for each element of PGL(2,9)); the square class of the determinant of
such a representative is the one of the group element.
-/

namespace AM

abbrev F := ZMod 3 × ZMod 3

def fadd (x y : F) : F := (x.1 + y.1, x.2 + y.2)
def fmul (x y : F) : F := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def fneg (x : F) : F := (-x.1, -x.2)
def fsub (x y : F) : F := fadd x (fneg y)
/-- x⁸ = 1 for x ≠ 0, so x⁷ is the inverse. -/
def finv (x : F) : F :=
  let x2 := fmul x x; let x4 := fmul x2 x2; fmul (fmul x4 x2) x
/-- Frobenius x ↦ x³. -/
def frob (x : F) : F := fmul (fmul x x) x

/-- Sanity facts: F is the field with 9 elements under these operations. -/
theorem field_facts :
    (∀ x y : F, fmul x y = fmul y x) ∧
    (∀ x y z : F, fmul (fmul x y) z = fmul x (fmul y z)) ∧
    (∀ x y z : F, fmul x (fadd y z) = fadd (fmul x y) (fmul x z)) ∧
    (∀ x : F, x ≠ 0 → fmul x (finv x) = (1, 0)) ∧
    (∀ x : F, frob x = (x.1, -x.2)) := by decide

abbrev Pt := Option F
abbrev Mat := F × F × F × F

def det (M : Mat) : F := fsub (fmul M.1 M.2.2.2) (fmul M.2.1 M.2.2.1)

def isSq (d : F) : Bool := decide (∃ y : F, fmul y y = d)

/-- The Möbius map of `M` applied to a point. -/
def mob (M : Mat) : Pt → Pt
  | none => if M.2.2.1 = 0 then none else some (fmul M.1 (finv M.2.2.1))
  | some x =>
    let den := fadd (fmul M.2.2.1 x) M.2.2.2
    if den = 0 then none else some (fmul (fadd (fmul M.1 x) M.2.1) (finv den))

/-- The twisted map x ↦ (a x^q + b)/(c x^q + d). -/
def tmob (M : Mat) : Pt → Pt
  | none => mob M none
  | some x => mob M (some (frob x))

/-- First non-zero entry equal to 1: one representative per element of PGL(2,9). -/
def normed (M : Mat) : Bool :=
  if M.1 ≠ 0 then M.1 = (1, 0) else
  if M.2.1 ≠ 0 then M.2.1 = (1, 0) else
  if M.2.2.1 ≠ 0 then M.2.2.1 = (1, 0) else M.2.2.2 = (1, 0)

def PGLmats : Finset Mat := Finset.univ.filter (fun M => det M ≠ 0 ∧ normed M = true)

def img (f : Pt → Pt) (X : Finset Pt) : Finset Pt := X.image f

/-- Orbit of X under PGL(2,9). -/
def orbPGL (X : Finset Pt) : Finset (Finset Pt) := PGLmats.image (fun M => img (mob M) X)
/-- Orbit of X under PSL(2,9). -/
def orbPSL (X : Finset Pt) : Finset (Finset Pt) :=
  (PGLmats.filter (fun M => isSq (det M) = true)).image (fun M => img (mob M) X)
/-- Orbit of X under TW(2,9). -/
def orbTW (X : Finset Pt) : Finset (Finset Pt) :=
  orbPSL X ∪ (PGLmats.filter (fun M => isSq (det M) = false)).image (fun M => img (tmob M) X)

def X : Finset Pt := {some (2, 0), some (0, 1), some (2, 1), some (1, 2), some (2, 2)}

theorem card_PGLmats : PGLmats.card = 720 := by decide +kernel

/-! ## Computation through a bit code of point sets

To keep the kernel check small, each point set is coded by a natural number (bit `idx p` set
iff `p ∈ S`); the code is injective, so orbit sizes and orbit equalities can be read off the
sets of codes. -/

def idx : Pt → ℕ
  | none => 9
  | some x => x.1.val + 3 * x.2.val

def code (S : Finset Pt) : ℕ := ∑ p ∈ S, 2 ^ idx p

theorem mem_iff_testBit : ∀ S : Finset Pt, ∀ p : Pt, p ∈ S ↔ (code S).testBit (idx p) = true := by
  decide +kernel

theorem code_inj : Function.Injective code := by
  intro S T h
  ext p
  rw [mem_iff_testBit S p, mem_iff_testBit T p, h]

def orbPGLc (X : Finset Pt) : Finset ℕ := PGLmats.image (fun M => code (img (mob M) X))
def orbPSLc (X : Finset Pt) : Finset ℕ :=
  (PGLmats.filter (fun M => isSq (det M) = true)).image (fun M => code (img (mob M) X))
def orbTWc (X : Finset Pt) : Finset ℕ :=
  orbPSLc X ∪ (PGLmats.filter (fun M => isSq (det M) = false)).image (fun M => code (img (tmob M) X))

theorem PGL_c (X : Finset Pt) : (orbPGL X).image code = orbPGLc X := by
  simp only [orbPGL, orbPGLc, Finset.image_image]; rfl
theorem PSL_c (X : Finset Pt) : (orbPSL X).image code = orbPSLc X := by
  simp only [orbPSL, orbPSLc, Finset.image_image]; rfl
theorem TW_c (X : Finset Pt) : (orbTW X).image code = orbTWc X := by
  simp only [orbTW, orbTWc, Finset.image_union, Finset.image_image, PSL_c]; rfl

theorem card_c (A : Finset (Finset Pt)) : A.card = (A.image code).card :=
  (Finset.card_image_of_injective A code_inj).symm

theorem eq_c {A B : Finset (Finset Pt)} : A = B ↔ A.image code = B.image code :=
  (Finset.image_injective code_inj).eq_iff.symm

theorem case_c_sizes :
    (orbPSL X).card = 36 ∧ (orbTW X).card = 36 ∧ (orbPGL X).card = 72 := by
  rw [card_c, card_c (orbTW X), card_c (orbPGL X), PSL_c, TW_c, PGL_c]
  decide +kernel

/-- Case (c) of Lemma 4: PSL(X) = TW(X) ≠ PGL(X). -/
theorem case_c : orbPSL X = orbTW X ∧ orbTW X ≠ orbPGL X := by
  rw [eq_c, Ne, eq_c, PSL_c, TW_c, PGL_c]
  decide +kernel

/-- The diagonal map x ↦ x/(1+i) (determinant 1+i, a non-square: it has order 8). -/
def δ : Mat := ((1, 0), (0, 0), (0, 0), (1, 1))

theorem delta_nonsq : det δ ≠ 0 ∧ isSq (det δ) = false ∧ normed δ = true := by decide

/-- Y = δ(X), a set in the PGL-orbit of X outside its PSL-orbit. -/
def Y : Finset Pt := img (mob δ) X

set_option maxHeartbeats 2000000 in
/-- Open problem 1: the 5-PGL(2,9)-orbit of X is the union of two distinct 5-TW(2,9)-orbits. -/
theorem open_problem_1 :
    Y ∈ orbPGL X ∧ orbTW Y ≠ orbTW X ∧ Disjoint (orbTW X) (orbTW Y) ∧
      orbPGL X = orbTW X ∪ orbTW Y := by
  have h1 : Y ∈ orbPGL X := Finset.mem_image.2 ⟨δ, by simp [PGLmats, delta_nonsq], rfl⟩
  have h2 : orbTW Y ≠ orbTW X := by
    rw [Ne, eq_c, TW_c, TW_c]; decide +kernel
  have h3 : Disjoint (orbTW X) (orbTW Y) := by
    rw [← Finset.disjoint_image code_inj, TW_c, TW_c]; decide +kernel
  have h4c : orbPGLc X = orbTWc X ∪ orbTWc Y := by decide +kernel
  have h4 : orbPGL X = orbTW X ∪ orbTW Y := by
    rw [eq_c, Finset.image_union, PGL_c, TW_c, TW_c]; exact h4c
  exact ⟨h1, h2, h3, h4⟩

end AM
