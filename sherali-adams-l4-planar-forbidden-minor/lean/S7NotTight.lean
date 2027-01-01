/-
  AI-assisted proof (Claude).
  Theorem 1 of the write-up: LP+L4 (Sherali-Adams level 4) is not tight on the
  planar 7-vertex graph S7 (graph6 FUz^o).  Pure kernel computation in Int, no
  Mathlib, no native_decide.

  Moment vectors are indexed by bitmasks T < 128 (subsets of the 7 variables).
  All moments are scaled by 20: Ysc T = 20 * y_T, so y_∅ = 1 becomes Ysc 0 = 20.
  For a set S and an assignment "the variables in x are 1, the rest of S are 0"
  (x ⊆ S), the probability given by the moments is the Möbius inversion
     p(S,x) = Σ_{x ⊆ T ⊆ S} (-1)^{|T|-|x|} y_T .
  L4 membership: y_∅ = 1 and p(S,x) ≥ 0 for every S with |S| ≤ 4 and x ⊆ S
  (every such S carries a nonnegative distribution whose moments are the y_T).
-/

def edges : List (Nat × Nat) := [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]
def aNode : List Int := [4, 1, -2, 0, -1, 0, -1]
def aEdge : List Int := [-2, -1, -1, -1, -1, -1, 1, -1, 1, 2, 2, 1, -1, -1, 1]

/-- 20 * y_T for the certificate point (index = bitmask of T). -/
def Ysc : List Int := [20, 8, 4, 0, 16, 8, 4, 0, 16, 8, 4, 0, 12, 8, 4, 0, 8, 4, 0, 0, 4, 4, 0, 0, 8, 4, 0, 0, 4, 4, 0, 0, 16, 8, 4, 0, 12, 8, 4, 0, 12, 8, 4, 0, 8, 8, 4, 0, 8, 4, 0, 0, 4, 4, 0, 0, 8, 4, 0, 0, 4, 0, 0, 0, 8, 4, 0, 0, 4, 4, 0, 0, 8, 4, 0, 0, 4, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 8, 4, 0, 0, 4, 4, 0, 0, 8, 4, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0]

def popc : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, m => if m = 0 then 0 else (m % 2) + popc fuel (m / 2)

def pc (m : Nat) : Nat := popc 8 m

def sub (a b : Nat) : Bool := (a &&& b) == a   -- a ⊆ b

/-- 20 * p(S,x). -/
def prob (y : List Int) (S x : Nat) : Int :=
  ((List.range 128).filter (fun T => sub x T && sub T S)).foldl
    (fun acc T => if (pc T - pc x) % 2 == 0 then acc + y.getD T 0 else acc - y.getD T 0) 0

/-- membership of y/20 in L4 -/
def inL4 (y : List Int) : Prop :=
  y.getD 0 0 = 20 ∧ ∀ S, S < 128 → pc S ≤ 4 → ∀ x, x < 128 → sub x S = true → 0 ≤ prob y S x

instance (y : List Int) : Decidable (inL4 y) := by unfold inL4; infer_instance

/-- 20 * (LP objective at y/20): Σ a_v y_v + Σ w_e y_e. -/
def lpObj (y : List Int) : Int :=
  ((List.range 7).foldl (fun acc v => acc + aNode.getD v 0 * y.getD (2^v) 0) 0) +
  ((List.range edges.length).foldl (fun acc k =>
     let e := edges.getD k (0,0); acc + aEdge.getD k 0 * y.getD (2^e.1 + 2^e.2) 0) 0)

def bit (x i : Nat) : Int := if (x / 2^i) % 2 = 1 then 1 else 0

/-- integer objective f(x), x a bitmask in {0,1}^7 -/
def f (x : Nat) : Int :=
  ((List.range 7).foldl (fun acc v => acc + aNode.getD v 0 * bit x v) 0) +
  ((List.range edges.length).foldl (fun acc k =>
     let e := edges.getD k (0,0); acc + aEdge.getD k 0 * (bit x e.1 * bit x e.2)) 0)

theorem cert_in_L4 : inL4 Ysc := by decide +kernel

theorem lp_value : lpObj Ysc = -44 := by decide +kernel     -- LP value -11/5

theorem int_min : ∀ x, x < 128 → -2 ≤ f x := by decide +kernel

theorem int_min_attained : f 4 = -2 := by decide +kernel   -- x2 = 1, others 0

/-- Main theorem: the point y = Ysc/20 lies in L4 and has LP value -11/5, while
    every 0/1 point has value ≥ -2.  So LP+L4 is not tight on S7. -/
theorem not_tight : inL4 Ysc ∧ lpObj Ysc < 20 * (-2) ∧ (∀ x, x < 128 → -2 ≤ f x) ∧ f 4 = -2 :=
  ⟨cert_in_L4, by rw [lp_value]; decide, int_min, int_min_attained⟩

#print axioms not_tight
