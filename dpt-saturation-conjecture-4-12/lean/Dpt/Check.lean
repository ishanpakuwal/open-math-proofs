/-! Computable search checker for the finite step (codes are naturals, coordinate j = testBit j). -/
namespace Dpt

abbrev Pat := Bool × Bool × Bool

def allPP : List Pat :=
  [(false,false,false),(true,true,false),(true,false,true),(false,true,true),(true,true,true)]

def pat (a b c j : Nat) : Pat := (a.testBit j, b.testBit j, c.testBit j)

/-- all five patterns of `F` occur among the coordinates of `(a,b,c)` -/
def fullF (m a b c : Nat) : Bool :=
  allPP.all fun p => (List.range m).any fun j => pat a b c j == p

/-- `(v,x,y)` witnesses that flipping coordinate `j` of `v` creates `F` -/
def wit (m v x y j : Nat) : Bool :=
  let t : Pat := (!v.testBit j, x.testBit j, y.testBit j)
  allPP.contains t && !((List.range m).any fun i => pat v x y i == t) &&
    allPP.all fun p => p == t || (List.range m).any fun i => pat v x y i == p

def ffreeL (m : Nat) (L : List Nat) : Bool :=
  L.all fun a => L.all fun b => L.all fun c => a == b || b == c || a == c || !fullF m a b c

def pruneL (m : Nat) (R C : List Nat) : List Nat :=
  C.filter fun c => R.contains c || R.all fun x => R.all fun y => x == y || !fullF m c x y

def twinKids (m : Nat) (R C : List Nat) (v j : Nat) : List (List Nat × List Nat) :=
  (List.range m).filterMap fun k =>
    if k != j && (v.testBit j != v.testBit k) then
      let C' := C.filter fun w => w == v || w.testBit j == w.testBit k
      if R.all C'.contains then some (R, C') else none
    else none

def witKids (m : Nat) (R C : List Nat) (v j : Nat) : List (List Nat × List Nat) :=
  C.flatMap fun x => C.filterMap fun y =>
    if x < y && x != v && y != v && wit m v x y j then
      let R' := x :: y :: R
      if ffreeL m R' then
        let C' := pruneL m R' C
        if R'.all C'.contains then some (R', C') else none
      else none
    else none

def children (m : Nat) (R C : List Nat) (v j : Nat) : List (List Nat × List Nat) :=
  twinKids m R C v j ++ witKids m R C v j

def node (m : Nat) : Nat → List (Nat × Nat) → List Nat → List Nat → Option (List (Nat × Nat))
  | 0, _, _, _ => none
  | _+1, [], _, _ => none
  | fuel+1, (v,j)::cert, R, C =>
    if R.contains v && decide (j < m) then
      (children m R C v j).foldl (fun acc ch => acc.bind fun c => node m fuel c ch.1 ch.2) (some cert)
    else none

def nonconstB (m x : Nat) : Bool :=
  (List.range m).any fun i => (List.range m).any fun j => x.testBit i != x.testBit j

def startU (u : Nat) : Bool := u.testBit 0 && u.testBit 1 && !u.testBit 2 && u.testBit 3
def startV (v : Nat) : Bool := v.testBit 0 && !v.testBit 1 && v.testBit 2 && v.testBit 3
def startW (w : Nat) : Bool := !w.testBit 0 && w.testBit 1 && w.testBit 2 && w.testBit 3
def noFFF (m u v w : Nat) : Bool := (List.range m).all fun j => u.testBit j || v.testBit j || w.testBit j

def starts (m : Nat) : List (Nat × Nat × Nat) :=
  ((List.range (2^m)).filter startU).flatMap fun u => ((List.range (2^m)).filter startV).flatMap fun v =>
    (((List.range (2^m)).filter startW).filter fun w => noFFF m u v w).map fun w => (u, v, w)

def C0 (m : Nat) : List Nat := (List.range (2^m)).filter (nonconstB m)

def checkStart (m : Nat) (s : Nat × Nat × Nat) (cert : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  let R := [s.1, s.2.1, s.2.2]
  node m 50 cert R (pruneL m R (C0 m))

end Dpt
