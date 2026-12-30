import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LexFam

/-- Vertices of `G_k`: four cliques `A, B, C, D` indexed by `ℤ_k` (as `0,…,k-1`), and `f`, `g`. -/
inductive Vx where
  | A (i : ℤ) | B (i : ℤ) | C (i : ℤ) | D (i : ℤ) | f | g
  deriving DecidableEq

open Vx

variable (k : ℤ)

def Val : Vx → Prop
  | A i => 0 ≤ i ∧ i < k
  | B i => 0 ≤ i ∧ i < k
  | C i => 0 ≤ i ∧ i < k
  | D i => 0 ≤ i ∧ i < k
  | f => True
  | g => True

/-! Index arithmetic mod `k`, ranks by circular distance, and the closed-form positions. -/

def nx (x : ℤ) : ℤ := if x + 1 = k then 0 else x + 1
lemma nx.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ nx k x = 0) ∨
    (x + 1 ≠ k ∧ nx k x = x + 1) := by
  simp only [nx]; split_ifs at * <;> (try split_ifs at *) <;> omega

def pr (x : ℤ) : ℤ := if x = 0 then k - 1 else x - 1
lemma pr.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x = 0 ∧ pr k x = k - 1) ∨
    (x ≠ 0 ∧ pr k x = x - 1) := by
  simp only [pr]; split_ifs at * <;> (try split_ifs at *) <;> omega

def r1 (x : ℤ) : ℤ := if x = 0 then 0 else if 2 * x ≤ k then 2 * x - 1 else 2 * (k - x)
lemma r1.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x = 0 ∧ r1 k x = 0) ∨
    (x ≠ 0 ∧ 2 * x ≤ k ∧ r1 k x = 2 * x - 1) ∨
    (x ≠ 0 ∧ ¬ 2 * x ≤ k ∧ r1 k x = 2 * (k - x)) := by
  simp only [r1]; split_ifs at * <;> (try split_ifs at *) <;> omega

def rm1 (x : ℤ) : ℤ := if x = 0 then 0 else if 2 * (k - x) ≤ k then 2 * (k - x) - 1 else 2 * x
lemma rm1.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x = 0 ∧ rm1 k x = 0) ∨
    (x ≠ 0 ∧ 2 * (k - x) ≤ k ∧ rm1 k x = 2 * (k - x) - 1) ∨
    (x ≠ 0 ∧ ¬ 2 * (k - x) ≤ k ∧ rm1 k x = 2 * x) := by
  simp only [rm1]; split_ifs at * <;> (try split_ifs at *) <;> omega

def r1n (x : ℤ) : ℤ := r1 k (nx k x)
lemma r1n.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ r1n k x = 0) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (x + 1) ≤ k ∧ r1n k x = 2 * (x + 1) - 1) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (x + 1) ≤ k ∧ r1n k x = 2 * (k - (x + 1))) := by
  simp only [r1n, nx, r1]; split_ifs at * <;> (try split_ifs at *) <;> omega

def rm1n (x : ℤ) : ℤ := rm1 k (nx k x)
lemma rm1n.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ rm1n k x = 0) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (k - (x + 1)) ≤ k ∧ rm1n k x = 2 * (k - (x + 1)) - 1) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (k - (x + 1)) ≤ k ∧ rm1n k x = 2 * (x + 1)) := by
  simp only [rm1n, nx, rm1]; split_ifs at * <;> (try split_ifs at *) <;> omega

def r1nn (x : ℤ) : ℤ := r1 k (nx k (nx k x))
lemma r1nn.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ (0) + 1 ≠ k ∧ 2 * ((0) + 1) ≤ k ∧ r1nn k x = 2 * ((0) + 1) - 1) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 = k ∧ r1nn k x = 0) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 ≠ k ∧ ((x + 1) + 1) ≠ 0 ∧ 2 * ((x + 1) + 1) ≤ k ∧ r1nn k x = 2 * ((x + 1) + 1) - 1) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 ≠ k ∧ ((x + 1) + 1) ≠ 0 ∧ ¬ 2 * ((x + 1) + 1) ≤ k ∧ r1nn k x = 2 * (k - ((x + 1) + 1))) := by
  simp only [r1nn, nx, r1]; split_ifs at * <;> (try split_ifs at *) <;> omega

def mA (x : ℤ) : ℤ := if x = 0 then 3 * k else if x = 1 then 3 * k + 1 else 3 * k + 1 + x
def mB (x : ℤ) : ℤ := if x + 2 ≤ k then 2 * x + 2 else 2 * k - 1
def mC (x : ℤ) : ℤ := if x = 0 then 0 else 2 * x - 1
def reA (x : ℤ) : ℤ := mA k (k - 1 - rm1 k x)
lemma reA.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x = 0 ∧ (k - 1 - (0)) ≠ 0 ∧ (k - 1 - (0)) ≠ 1 ∧ reA k x = 3 * k + 1 + (k - 1 - (0))) ∨
    (x ≠ 0 ∧ 2 * (k - x) ≤ k ∧ (k - 1 - (2 * (k - x) - 1)) = 0 ∧ reA k x = 3 * k) ∨
    (x ≠ 0 ∧ 2 * (k - x) ≤ k ∧ (k - 1 - (2 * (k - x) - 1)) = 1 ∧ reA k x = 3 * k + 1) ∨
    (x ≠ 0 ∧ 2 * (k - x) ≤ k ∧ (k - 1 - (2 * (k - x) - 1)) ≠ 0 ∧ (k - 1 - (2 * (k - x) - 1)) ≠ 1 ∧ reA k x = 3 * k + 1 + (k - 1 - (2 * (k - x) - 1))) ∨
    (x ≠ 0 ∧ ¬ 2 * (k - x) ≤ k ∧ (k - 1 - (2 * x)) = 0 ∧ reA k x = 3 * k) ∨
    (x ≠ 0 ∧ ¬ 2 * (k - x) ≤ k ∧ (k - 1 - (2 * x)) = 1 ∧ reA k x = 3 * k + 1) ∨
    (x ≠ 0 ∧ ¬ 2 * (k - x) ≤ k ∧ (k - 1 - (2 * x)) ≠ 0 ∧ (k - 1 - (2 * x)) ≠ 1 ∧ reA k x = 3 * k + 1 + (k - 1 - (2 * x))) := by
  simp only [reA, mA, rm1]; split_ifs at * <;> (try split_ifs at *) <;> omega

def reB (x : ℤ) : ℤ := k + mB k (k - 1 - r1n k x)
lemma reB.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ ¬ (k - 1 - (0)) + 2 ≤ k ∧ reB k x = k + (2 * k - 1)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (x + 1) - 1)) + 2 ≤ k ∧ reB k x = k + (2 * (k - 1 - (2 * (x + 1) - 1)) + 2)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (k - (x + 1)))) + 2 ≤ k ∧ reB k x = k + (2 * (k - 1 - (2 * (k - (x + 1)))) + 2)) := by
  simp only [reB, mB, r1n, r1, nx]; split_ifs at * <;> (try split_ifs at *) <;> omega

def reC (x : ℤ) : ℤ := k + mC (k - 1 - rm1n k x)
lemma reC.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ (k - 1 - (0)) ≠ 0 ∧ reC k x = k + (2 * (k - 1 - (0)) - 1)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (k - (x + 1)) ≤ k ∧ (k - 1 - (2 * (k - (x + 1)) - 1)) = 0 ∧ reC k x = k + (0)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (k - (x + 1)) ≤ k ∧ (k - 1 - (2 * (k - (x + 1)) - 1)) ≠ 0 ∧ reC k x = k + (2 * (k - 1 - (2 * (k - (x + 1)) - 1)) - 1)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (k - (x + 1)) ≤ k ∧ (k - 1 - (2 * (x + 1))) = 0 ∧ reC k x = k + (0)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (k - (x + 1)) ≤ k ∧ (k - 1 - (2 * (x + 1))) ≠ 0 ∧ reC k x = k + (2 * (k - 1 - (2 * (x + 1))) - 1)) := by
  simp only [reC, mC, rm1n, rm1, nx]; split_ifs at * <;> (try split_ifs at *) <;> omega

def roA (x : ℤ) : ℤ := mA k (k - 1 - r1n k x)
lemma roA.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ (k - 1 - (0)) ≠ 0 ∧ (k - 1 - (0)) ≠ 1 ∧ roA k x = 3 * k + 1 + (k - 1 - (0))) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (x + 1) - 1)) = 0 ∧ roA k x = 3 * k) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (x + 1) - 1)) = 1 ∧ roA k x = 3 * k + 1) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (x + 1) - 1)) ≠ 0 ∧ (k - 1 - (2 * (x + 1) - 1)) ≠ 1 ∧ roA k x = 3 * k + 1 + (k - 1 - (2 * (x + 1) - 1))) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (k - (x + 1)))) = 0 ∧ roA k x = 3 * k) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (k - (x + 1)))) = 1 ∧ roA k x = 3 * k + 1) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (k - (x + 1)))) ≠ 0 ∧ (k - 1 - (2 * (k - (x + 1)))) ≠ 1 ∧ roA k x = 3 * k + 1 + (k - 1 - (2 * (k - (x + 1))))) := by
  simp only [roA, mA, r1n, r1, nx]; split_ifs at * <;> (try split_ifs at *) <;> omega

def roB (x : ℤ) : ℤ := k + mB k (k - 1 - rm1n k x)
lemma roB.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ ¬ (k - 1 - (0)) + 2 ≤ k ∧ roB k x = k + (2 * k - 1)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (k - (x + 1)) ≤ k ∧ (k - 1 - (2 * (k - (x + 1)) - 1)) + 2 ≤ k ∧ roB k x = k + (2 * (k - 1 - (2 * (k - (x + 1)) - 1)) + 2)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (k - (x + 1)) ≤ k ∧ (k - 1 - (2 * (x + 1))) + 2 ≤ k ∧ roB k x = k + (2 * (k - 1 - (2 * (x + 1))) + 2)) := by
  simp only [roB, mB, rm1n, rm1, nx]; split_ifs at * <;> (try split_ifs at *) <;> omega

def roC (x : ℤ) : ℤ := k + mC (k - 1 - r1nn k x)
lemma roC.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ (0) + 1 ≠ k ∧ 2 * ((0) + 1) ≤ k ∧ (k - 1 - (2 * ((0) + 1) - 1)) ≠ 0 ∧ roC k x = k + (2 * (k - 1 - (2 * ((0) + 1) - 1)) - 1)) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 = k ∧ (k - 1 - (0)) ≠ 0 ∧ roC k x = k + (2 * (k - 1 - (0)) - 1)) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 ≠ k ∧ ((x + 1) + 1) ≠ 0 ∧ 2 * ((x + 1) + 1) ≤ k ∧ (k - 1 - (2 * ((x + 1) + 1) - 1)) = 0 ∧ roC k x = k + (0)) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 ≠ k ∧ ((x + 1) + 1) ≠ 0 ∧ 2 * ((x + 1) + 1) ≤ k ∧ (k - 1 - (2 * ((x + 1) + 1) - 1)) ≠ 0 ∧ roC k x = k + (2 * (k - 1 - (2 * ((x + 1) + 1) - 1)) - 1)) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 ≠ k ∧ ((x + 1) + 1) ≠ 0 ∧ ¬ 2 * ((x + 1) + 1) ≤ k ∧ (k - 1 - (2 * (k - ((x + 1) + 1)))) = 0 ∧ roC k x = k + (0)) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 ≠ k ∧ ((x + 1) + 1) ≠ 0 ∧ ¬ 2 * ((x + 1) + 1) ≤ k ∧ (k - 1 - (2 * (k - ((x + 1) + 1)))) ≠ 0 ∧ roC k x = k + (2 * (k - 1 - (2 * (k - ((x + 1) + 1)))) - 1)) := by
  simp only [roC, mC, r1nn, r1, nx]; split_ifs at * <;> (try split_ifs at *) <;> omega

section Tac
open Lean Meta Elab Tactic

partial def collectSpecs (names : Array Name) (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc :=
    match e.getAppFn with
    | .const n _ =>
      if names.contains n && e.getAppNumArgs == 2 && !e.hasLooseBVars &&
          !acc.contains e then acc.push e else acc
    | _ => acc
  match e with
  | .app fn a => collectSpecs names a (collectSpecs names fn acc)
  | .lam _ t b _ => collectSpecs names b (collectSpecs names t acc)
  | .forallE _ t b _ => collectSpecs names b (collectSpecs names t acc)
  | .mdata _ b => collectSpecs names b acc
  | _ => acc

/-- Add the case-split specification of every `nx, pr, r1, rm1, mC, mB, mA` application. -/
elab "addspecs" : tactic => withMainContext do
  let names := #[``nx, ``pr, ``r1, ``rm1, ``r1n, ``rm1n, ``r1nn, ``reA, ``reB, ``reC, ``roA, ``roB, ``roC]
  let mut acc : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    acc := collectSpecs names (← instantiateMVars d.type) acc
  acc := collectSpecs names (← instantiateMVars (← getMainTarget)) acc
  for e in acc do
    let .const n _ := e.getAppFn | continue
    let pf ← mkAppM (n ++ `spec) e.getAppArgs
    let t ← inferType pf
    let g ← getMainGoal
    let (_, g') ← (← g.assert `hspec t pf).intro1P
    replaceMainGoal [g']

end Tac
