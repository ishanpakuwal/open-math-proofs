import Mathlib

/-! A finite automaton reading the two A-strips class by class (for the 8k board).
States are natural-number codes; see `mkSt`. -/

namespace KL.Auto

structure Opt where
  lE : Bool
  hE : Bool
  lO : Bool
  hO : Bool
deriving DecidableEq

def Opt.ok (o : Opt) : Bool := (o.lE || o.hE) && (o.lO || o.hO)

def allOpts : List Opt :=
  ((([false, true].flatMap fun a => [false, true].flatMap fun b =>
    [false, true].flatMap fun c => [false, true].map fun d => Opt.mk a b c d)).filter Opt.ok)

lemma mem_allOpts {o : Opt} (h : o.ok = true) : o ∈ allOpts := by
  rcases o with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [allOpts, Opt.ok]

/-- Number of A-edges at row cell (t, r) of a class with option `o`. -/
def dem (o : Opt) (t r : ℕ) : ℕ :=
  match t, r with
  | 0, 0 => 2 - o.lE.toNat
  | 0, _ => 2 - o.hE.toNat
  | 1, 0 => o.lO.toNat
  | 1, _ => o.hO.toNat
  | 2, 0 => o.lE.toNat
  | 2, _ => o.hE.toNat
  | _, 0 => 2 - o.lO.toNat
  | _, _ => 2 - o.hO.toNat

/-- The pieces of a class, by their two end cells (t, r). -/
def pieces (o : Opt) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (if o.lE && o.hE then [((0,0),(0,1)), ((2,0),(2,1))]
   else if o.hE then [((0,1),(2,1))] else [((0,0),(2,0))]) ++
  (if o.lO && o.hO then [((1,0),(1,1)), ((3,0),(3,1))]
   else if o.hO then [((1,1),(3,1))] else [((1,0),(3,0))])

def flip (sh : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (e.1 + sh, 1 - e.2)

/-- A short cycle: a piece of the left class whose two ends are joined by A-edges
to the two ends of a piece of the right class. -/
def cyc (oL oR : Opt) (bit : ℕ → ℕ → Bool) (sh : ℕ) : Bool :=
  (pieces oL).any fun e => bit e.1.1 e.1.2 && bit e.2.1 e.2.2 &&
    (pieces oR).any fun f => (f.1 == flip sh e.1 && f.2 == flip sh e.2) ||
      (f.1 == flip sh e.2 && f.2 == flip sh e.1)

def cells : List (ℕ × ℕ) := [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)]

/-- State code: 8 out-bits, option, first option, 6 seam bits. -/
def mkSt (b : ℕ → ℕ → Bool) (o f : Opt) (p : ℕ → ℕ → Bool) : ℕ :=
  Nat.bit (b 0 0) <| Nat.bit (b 0 1) <| Nat.bit (b 1 0) <| Nat.bit (b 1 1) <|
  Nat.bit (b 2 0) <| Nat.bit (b 2 1) <| Nat.bit (b 3 0) <| Nat.bit (b 3 1) <|
  Nat.bit o.lE <| Nat.bit o.hE <| Nat.bit o.lO <| Nat.bit o.hO <|
  Nat.bit f.lE <| Nat.bit f.hE <| Nat.bit f.lO <| Nat.bit f.hO <|
  Nat.bit (p 0 0) <| Nat.bit (p 0 1) <| Nat.bit (p 1 0) <| Nat.bit (p 1 1) <|
  Nat.bit (p 2 0) <| Nat.bit (p 2 1) 0

def outB (s t r : ℕ) : Bool := s.testBit (2*t+r)
def optOf (s : ℕ) : Opt := ⟨s.testBit 8, s.testBit 9, s.testBit 10, s.testBit 11⟩
def fstOf (s : ℕ) : Opt := ⟨s.testBit 12, s.testBit 13, s.testBit 14, s.testBit 15⟩
def pinB (s t r : ℕ) : Bool := s.testBit (16 + 2*t + r)

/-- Bit entering right cell (t, r) from left cell (t, 1-r). -/
def inc (s t r : ℕ) : Bool := outB s t (1 - r)

def valid (s : ℕ) (o : Opt) : Bool :=
  !cyc (optOf s) o (outB s) 0 &&
  cells.all fun c => (inc s c.1 c.2).toNat ≤ dem o c.1 c.2 && dem o c.1 c.2 ≤ (inc s c.1 c.2).toNat + 1

def next (s : ℕ) (o : Opt) : ℕ :=
  mkSt (fun t r => decide (dem o t r = (inc s t r).toNat + 1)) o (fstOf s) (pinB s)

/-- Initial class: seam bits `pc` (6-bit code). -/
def incI (pc t r : ℕ) : Bool := if t = 0 then false else pc.testBit (2*(t-1) + (1-r))

def validI (pc : ℕ) (o : Opt) : Bool :=
  cells.all fun c => (incI pc c.1 c.2).toNat ≤ dem o c.1 c.2 && dem o c.1 c.2 ≤ (incI pc c.1 c.2).toNat + 1

def initSt (pc : ℕ) (o : Opt) : ℕ :=
  mkSt (fun t r => decide (dem o t r = (incI pc t r).toNat + 1)) o o (fun t r => pc.testBit (2*t+r))

def accept (s : ℕ) : Bool :=
  !outB s 3 0 && !outB s 3 1 &&
  ([(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)] : List (ℕ × ℕ)).all (fun c => outB s c.1 c.2 == pinB s c.1 c.2) &&
  !cyc (optOf s) (fstOf s) (outB s) 1

inductive Tr
  | leaf
  | node (l : Tr) (v : ℕ) (r : Tr)

def Tr.mem : Tr → ℕ → Bool
  | .leaf, _ => false
  | .node l v r, s => if s = v then true else if s < v then l.mem s else r.mem s

def Tr.toList : Tr → List ℕ
  | .leaf => []
  | .node l v r => l.toList ++ v :: r.toList

lemma Tr.mem_toList {t : Tr} {s : ℕ} (h : t.mem s = true) : s ∈ t.toList := by
  induction t with
  | leaf => simp [Tr.mem] at h
  | node l v r ihl ihr =>
    simp only [Tr.mem] at h
    simp only [Tr.toList, List.mem_append, List.mem_cons]
    split_ifs at h with h1 h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inl (ihl h)
    · exact Or.inr (Or.inr (ihr h))

def checkInit (T : Tr) : Bool :=
  (List.range 64).all fun pc => allOpts.all fun o => !validI pc o || T.mem (initSt pc o)

def checkStep (T T' : Tr) : Bool :=
  T.toList.all fun s => allOpts.all fun o => !valid s o || T'.mem (next s o)

def checkAcc (T : Tr) : Bool := T.toList.all fun s => !accept s

end KL.Auto
