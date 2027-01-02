import Mathlib

namespace CU
variable {α : Type*}

/-- A list is square-free: no factor of the form `y ++ y` with `y` nonempty. -/
def SqFree (u : List α) : Prop := ∀ x y z : List α, u = x ++ y ++ y ++ z → y = []

/-- The image of a word under a morphism given by letter images. -/
def F (f : Fin 3 → List α) (v : List (Fin 3)) : List α := v.flatMap f

@[simp] theorem F_nil (f : Fin 3 → List α) : F f [] = [] := rfl
@[simp] theorem F_cons (f : Fin 3 → List α) (a : Fin 3) (v : List (Fin 3)) :
    F f (a :: v) = f a ++ F f v := by simp [F]
@[simp] theorem F_append (f : Fin 3 → List α) (v v' : List (Fin 3)) :
    F f (v ++ v') = F f v ++ F f v' := by simp [F]

variable (f : Fin 3 → List α) (Fac : List (Fin 3) → Prop)

/-- Short-factor hypothesis: images of factors of length ≤ 5 are square-free. -/
def Short : Prop := ∀ v, Fac v → v.length ≤ 5 → SqFree (F f v)

variable {f Fac}

/-- Currie's Lemma 3 step: if `F zs ++ p` is a suffix of `f t`, `p` a nonempty prefix of `f β`,
and `c :: zs ++ [β]` is a short factor, then `c ≠ t`. -/
theorem stepL (hS : Short f Fac) {t β c : Fin 3} {zs : List (Fin 3)} {p : List α}
    (hfac : Fac (c :: zs ++ [β])) (hlen : zs.length ≤ 3)
    (hp : p ≠ []) (hpre : p <+: f β) (hsuf : F f zs ++ p <:+ f t) : c ≠ t := by
  rintro rfl
  obtain ⟨p2, hp2⟩ := hpre
  obtain ⟨u1, hu1⟩ := hsuf
  have h := hS _ hfac (by simp; omega) u1 (F f zs ++ p) p2 (by
    simp only [List.cons_append, F_cons, F_append, F_nil, List.append_nil]
    rw [← hu1, ← hp2]; simp)
  simp at h; exact hp h.2

/-- Mirror (Currie's Lemma 4 step). -/
theorem stepR (hS : Short f Fac) {t a0 c : Fin 3} {zs : List (Fin 3)} {s : List α}
    (hfac : Fac (a0 :: zs ++ [c])) (hlen : zs.length ≤ 3)
    (hs : s ≠ []) (hsuf : s <:+ f a0) (hpre : s ++ F f zs <+: f t) : c ≠ t := by
  rintro rfl
  obtain ⟨s1, hs1⟩ := hsuf
  obtain ⟨t2, ht2⟩ := hpre
  have h := hS _ hfac (by simp; omega) s1 (s ++ F f zs) t2 (by
    simp only [List.cons_append, F_cons, F_append, F_nil, List.append_nil]
    rw [← hs1, ← ht2]; simp)
  simp at h; exact hs h.1

end CU
