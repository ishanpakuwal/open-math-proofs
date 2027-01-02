import MQ.Walk
import MQ.Defs
open Finset

namespace MQ

/-! The rotational construction.  Vertices of the model: `ZMod d ⊕ ℕ`
(the right summand is the part of the `∞` vertices). -/

section Model
variable (s n d : ℕ) [NeZero d]

abbrev Pt := ZMod d ⊕ ℕ

variable {s n d}

/-- encoding of the model in `Fin s × Fin n` -/
def enc (hs : 2 ≤ s) (hn : 1 ≤ n) (hd : d = (s-1)*n) : Pt d → Fin s × Fin n
  | Sum.inl x => (⟨x.val % (s-1), by have := Nat.mod_lt x.val (show 0 < s-1 by omega); omega⟩,
      ⟨x.val / (s-1), by
        have hx := ZMod.val_lt x
        rw [Nat.div_lt_iff_lt_mul (by omega)]; have : d = n * (s-1) := by rw [hd, mul_comm]
        omega⟩)
  | Sum.inr a => (⟨s-1, by omega⟩, ⟨a % n, Nat.mod_lt _ (by omega)⟩)

variable (hs : 2 ≤ s) (hn : 1 ≤ n) (hd : d = (s-1)*n)

lemma enc_inl_inj {x y : ZMod d} (h : enc hs hn hd (Sum.inl x) = enc hs hn hd (Sum.inl y)) :
    x = y := by
  simp only [enc, Prod.mk.injEq, Fin.mk.injEq] at h
  apply ZMod.val_injective
  rw [← Nat.div_add_mod x.val (s-1), ← Nat.div_add_mod y.val (s-1), h.1, h.2]

lemma enc_inl_ne_inr (x : ZMod d) (a : ℕ) : enc hs hn hd (Sum.inl x) ≠ enc hs hn hd (Sum.inr a) := by
  intro h
  simp only [enc, Prod.mk.injEq, Fin.mk.injEq] at h
  have := Nat.mod_lt x.val (show 0 < s-1 by omega); omega

lemma enc_inr_inj {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : enc hs hn hd (Sum.inr a) = enc hs hn hd (Sum.inr b)) : a = b := by
  simp only [enc, Prod.mk.injEq, Fin.mk.injEq, true_and] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- part of an encoded finite vertex, read in `ZMod (s-1)` -/
lemma enc_part_eq_iff (x y : ZMod d) :
    (enc hs hn hd (Sum.inl x)).1 = (enc hs hn hd (Sum.inl y)).1 ↔
      (ZMod.castHom (show (s-1) ∣ d by rw [hd]; exact dvd_mul_right _ _) (ZMod (s-1)) x =
       ZMod.castHom (show (s-1) ∣ d by rw [hd]; exact dvd_mul_right _ _) (ZMod (s-1)) y) := by
  have : NeZero (s-1) := ⟨by omega⟩
  simp only [enc, Fin.mk.injEq, ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [ZMod.natCast_eq_natCast_iff']

/-- shift of a model vertex -/
def sh (t : ZMod d) : Pt d → Pt d
  | Sum.inl x => Sum.inl (x + t)
  | Sum.inr a => Sum.inr a

end Model

section Starter
variable {d : ℕ} [NeZero d] (S : Finset ℕ)

/-- left vertex of step `p` of the starter -/
def Lf (p : ℕ) : Pt d :=
  if IsPair S p then Sum.inl (-((lb S p + 1 : ℕ) : ZMod d)) else Sum.inr (p - lb S p)

/-- right vertex of step `p` -/
def Rt (p : ℕ) : Pt d := Sum.inl (p : ZMod d)

end Starter

/-- small helper: equal casts of small naturals are equal -/
lemma cast_inj_small {d a b : ℕ} (ha : a < d) (hb : b < d) (h : (a : ZMod d) = (b : ZMod d)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; exact h

lemma cast_ne_zero_small {d a : ℕ} (h0 : 0 < a) (ha : a < d) : (a : ZMod d) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

end MQ
