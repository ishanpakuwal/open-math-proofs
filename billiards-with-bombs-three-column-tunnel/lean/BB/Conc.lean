import BB.Model

/-! Concrete, kernel-friendly simulation: the erased walls inside a box are a bitset `ℕ`. -/

namespace BB

structure Box where
  x0 : ℤ
  y0 : ℤ
  w : ℕ
  h : ℕ

def inBox (B : Box) (u : Wall) : Bool :=
  decide (B.x0 ≤ u.x) && decide (u.x < B.x0 + B.w) && decide (B.y0 ≤ u.y) && decide (u.y < B.y0 + B.h)

def idxZ (B : Box) (u : Wall) : ℤ := 2 * ((u.x - B.x0) * B.h + (u.y - B.y0)) + (if u.vert then 1 else 0)

def idx (B : Box) (u : Wall) : ℕ := (idxZ B u).toNat

def mem (B : Box) (b : ℕ) (u : Wall) : Bool := inBox B u && b.testBit (idx B u)

structure CSt where
  x : ℤ
  y : ℤ
  dx : Bool
  dy : Bool
  ph : ℕ
  b : ℕ
  deriving DecidableEq

def CSt.wall (c : CSt) : Wall :=
  if c.ph = 11 then ⟨true, if c.dx then c.x + 1 else c.x, c.y⟩
  else ⟨false, c.x, if c.dy then c.y + 1 else c.y⟩

def cstep (B : Box) (c : CSt) : Option CSt :=
  if inBox B c.wall then
    if mem B c.b c.wall then
      if c.ph = 11 then some { c with x := c.x + sgn c.dx, ph := (c.ph + 1) % 12 }
      else some { c with y := c.y + sgn c.dy, ph := (c.ph + 1) % 12 }
    else
      if c.ph = 11 then some { c with dx := !c.dx, b := c.b ||| 2 ^ idx B c.wall, ph := (c.ph + 1) % 12 }
      else some { c with dy := !c.dy, b := c.b ||| 2 ^ idx B c.wall, ph := (c.ph + 1) % 12 }
  else none

def crun (B : Box) : ℕ → CSt → Option CSt
  | 0, c => some c
  | n + 1, c => match cstep B c with
    | some c' => crun B n c'
    | none => none

lemma crun_trans {B : Box} {m n : ℕ} {a b c : CSt} (h1 : crun B m a = some b)
    (h2 : crun B n b = some c) : crun B (m + n) a = some c := by
  induction m generalizing a with
  | zero => simp [crun] at h1; subst h1; simpa using h2
  | succ m ih =>
    rw [Nat.succ_add]; simp only [crun] at h1 ⊢
    split at h1
    · rename_i a' ha; first | exact ih h1 | (rw [ha]; exact ih h1)
    · simp at h1

end BB
