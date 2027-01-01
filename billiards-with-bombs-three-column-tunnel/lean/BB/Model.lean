import Mathlib

/-!
# Billiards with bombs (Newkirk, arXiv 1506.00683), single-wall bomb, slope 11

The plane carries the unit square grid. A *wall* is a unit segment of the grid:
`⟨false, x, y⟩` is the horizontal wall `[x, x+1] × {y}`, `⟨true, x, y⟩` the vertical wall
`{x} × [y, y+1]`. The ball moves in the cell `[x, x+1] × [y, y+1]` with direction
`(±1, ±11)`; every wall it hits is erased, and the ball reflects off it as in ordinary billiards.

As in Section 3 of the paper we describe the motion by its *cutting sequence*: since reflections
only change signs, the sequence of grid lines the ball meets (its *encounters*) is that of the
straight line of slope 11, i.e. the periodic word `H^11 V` (11 horizontal encounters, then one
vertical one). The *phase* `ph ∈ {0,…,11}` is the number of horizontal encounters since the last
vertical one; it is the paper's number of the starting location (Definition 7.1). At an encounter
the ball meets the wall in front of it: if that wall is already erased it passes into the next
cell, otherwise it erases the wall and the corresponding velocity component changes sign.
-/

namespace BB

/-- A unit wall of the grid: horizontal `[x,x+1]×{y}` (`vert = false`) or vertical
`{x}×[y,y+1]` (`vert = true`). -/
structure Wall where
  vert : Bool
  x : ℤ
  y : ℤ
  deriving DecidableEq, Repr

/-- State of the system: the cell `[x,x+1]×[y,y+1]` containing the ball, the signs of its
velocity (`true` = positive), the phase in the cutting sequence, and the set of erased walls. -/
structure St where
  x : ℤ
  y : ℤ
  dx : Bool
  dy : Bool
  ph : ℕ
  E : Wall → Bool

/-- `+1` or `-1`. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- The wall met at the next encounter. -/
def nextWall (s : St) : Wall :=
  if s.ph = 11 then ⟨true, if s.dx then s.x + 1 else s.x, s.y⟩
  else ⟨false, s.x, if s.dy then s.y + 1 else s.y⟩

/-- Add a wall to a set of walls. -/
def upd (E : Wall → Bool) (w : Wall) : Wall → Bool := fun u => E u || decide (u = w)

/-- One encounter. -/
def step (s : St) : St :=
  if s.E (nextWall s) then
    if s.ph = 11 then { s with x := s.x + sgn s.dx, ph := (s.ph + 1) % 12 }
    else { s with y := s.y + sgn s.dy, ph := (s.ph + 1) % 12 }
  else
    if s.ph = 11 then { s with dx := !s.dx, E := upd s.E (nextWall s), ph := (s.ph + 1) % 12 }
    else { s with dy := !s.dy, E := upd s.E (nextWall s), ph := (s.ph + 1) % 12 }

/-- `n` encounters. -/
def run : ℕ → St → St
  | 0, s => s
  | n + 1, s => run n (step s)

/-- The ball starts in the unit square heading right and up, in phase `p` (starting
location `p` in the paper's numbering), with no wall erased. -/
def start (p : ℕ) : St := ⟨0, 0, true, true, p, fun _ => false⟩

/-- The next encounter is a collision (the wall in front is still there). -/
def collides (s : St) : Bool := !s.E (nextWall s)

/-- The walls met during the next `n` encounters. -/
def encs : ℕ → St → List Wall
  | 0, _ => []
  | n + 1, s => nextWall s :: encs n (step s)

/-- Translate a wall. -/
def Wall.sh (w : Wall) (a b : ℤ) : Wall := ⟨w.vert, w.x + a, w.y + b⟩

end BB
