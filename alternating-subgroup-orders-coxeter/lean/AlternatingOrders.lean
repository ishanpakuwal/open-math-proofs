import Mathlib

/-!
# Brenti–Reiner–Roichman, *Alternating subgroups of Coxeter groups* (JCTA 2008), Section 2.

Generic part: word length, odd palindromes, the left/right weak orders and the left strong
order on a finite group with a generating list `gens` (in the application, `R ∪ R⁻¹`).
-/

open Relation

namespace BRR

section Gen
variable {G : Type*} [Group G]

/-- `k` is the length of `w` for the generating list `gens`: some word of length `k` in `gens`
has product `w`, and no shorter word does. -/
def IsWordLen (gens : List G) (w : G) (k : ℕ) : Prop :=
  (∃ l : List G, (∀ x ∈ l, x ∈ gens) ∧ l.length = k ∧ l.prod = w) ∧
  ∀ l : List G, (∀ x ∈ l, x ∈ gens) → l.prod = w → k ≤ l.length

/-- Odd palindromic words `(a₁, …, a_ℓ)`, `ℓ` odd, `a_{ℓ+1-i} = a_i`. -/
inductive IsPal : List G → Prop
  | single (a : G) : IsPal [a]
  | cons (a : G) (l : List G) : IsPal l → IsPal (a :: (l ++ [a]))

/-- Definition 2.5.1: `g` is an (odd) palindrome if an odd palindromic word in `gens`
factors it. -/
def Palindrome (gens : List G) (g : G) : Prop :=
  ∃ l : List G, (∀ x ∈ l, x ∈ gens) ∧ IsPal l ∧ l.prod = g

/-- `P_L(w)`: the palindromes that shorten `w` from the left. -/
def PL (gens : List G) (ℓ : G → ℕ) (w : G) : Set G :=
  {p | Palindrome gens p ∧ ℓ (p * w) < ℓ w}

/-- Generating relation of the left weak order: `w ⋖ r w`, `r ∈ R ∪ R⁻¹`, length up by one. -/
def covL (gens : List G) (ℓ : G → ℕ) (a b : G) : Prop :=
  ∃ g ∈ gens, b = g * a ∧ ℓ b = ℓ a + 1
/-- Generating relation of the right weak order. -/
def covR (gens : List G) (ℓ : G → ℕ) (a b : G) : Prop :=
  ∃ g ∈ gens, b = a * g ∧ ℓ b = ℓ a + 1
/-- Generating relation of the left strong order: `w → p w`, `p` a palindrome, length up. -/
def covS (gens : List G) (ℓ : G → ℕ) (a b : G) : Prop :=
  ∃ p, Palindrome gens p ∧ b = p * a ∧ ℓ a < ℓ b

/-- The orders are the reflexive–transitive closures (Definition 2.6.1). -/
def leLW (gens : List G) (ℓ : G → ℕ) := ReflTransGen (covL gens ℓ)
def leRW (gens : List G) (ℓ : G → ℕ) := ReflTransGen (covR gens ℓ)
def leLS (gens : List G) (ℓ : G → ℕ) := ReflTransGen (covS gens ℓ)

/-- Cover relation of a relation `le`. -/
def IsCover (le : G → G → Prop) (a b : G) : Prop :=
  a ≠ b ∧ le a b ∧ ∀ c, le a c → le c b → c = a ∨ c = b

/-- A maximal chain: a list of successive covers from a minimal to a maximal element. -/
def IsMaxChain (le : G → G → Prop) (l : List G) : Prop :=
  l.IsChain (IsCover le) ∧ (∃ a, l.head? = some a ∧ ∀ z, le z a → z = a) ∧
    (∃ b, l.getLast? = some b ∧ ∀ z, le b z → z = b)

variable (gens : List G) (ℓ : G → ℕ) (Wp : List G)

theorem len_upper (h1 : (1 : G) ∈ Wp) (h0 : ℓ 1 = 0)
    (hstep : ∀ w ∈ Wp, ∀ g ∈ gens, g * w ∈ Wp ∧ ℓ (g * w) ≤ ℓ w + 1) :
    ∀ l : List G, (∀ x ∈ l, x ∈ gens) → l.prod ∈ Wp ∧ ℓ l.prod ≤ l.length := by
  intro l hl
  induction l with
  | nil => simp [h1, h0]
  | cons g l ih =>
    have h := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hg := hstep _ h.1 g (hl g List.mem_cons_self)
    simp only [List.prod_cons, List.length_cons]
    exact ⟨hg.1, by omega⟩

theorem len_lower (h0 : ℓ 1 = 0)
    (hdown : ∀ w ∈ Wp, w ≠ 1 → ∃ g ∈ gens, ∃ v ∈ Wp, w = g * v ∧ ℓ w = ℓ v + 1) :
    ∀ n, ∀ w ∈ Wp, ℓ w = n → ∃ l : List G, (∀ x ∈ l, x ∈ gens) ∧ l.length = ℓ w ∧ l.prod = w := by
  intro n
  induction n with
  | zero =>
    intro w hw hn
    by_cases h : w = 1
    · exact ⟨[], by simp, by simp [hn], by simp [h]⟩
    · obtain ⟨g, -, v, -, -, hv⟩ := hdown w hw h; omega
  | succ n ih =>
    intro w hw hn
    by_cases h : w = 1
    · subst h; omega
    · obtain ⟨g, hg, v, hv, rfl, hl⟩ := hdown w hw h
      obtain ⟨l, hl1, hl2, hl3⟩ := ih v hv (by omega)
      refine ⟨g :: l, ?_, by simp [hl2, hl], by simp [hl3]⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hg
      · exact hl1 x hx

/-- From the local table checks: `ℓ` is the word length on `Wp`, and `Wp` is exactly the set
of products of words in `gens`. -/
theorem len_spec (h1 : (1 : G) ∈ Wp) (h0 : ℓ 1 = 0)
    (hstep : ∀ w ∈ Wp, ∀ g ∈ gens, g * w ∈ Wp ∧ ℓ (g * w) ≤ ℓ w + 1)
    (hdown : ∀ w ∈ Wp, w ≠ 1 → ∃ g ∈ gens, ∃ v ∈ Wp, w = g * v ∧ ℓ w = ℓ v + 1) :
    (∀ w ∈ Wp, IsWordLen gens w (ℓ w)) ∧
      ∀ w, w ∈ Wp ↔ ∃ l : List G, (∀ x ∈ l, x ∈ gens) ∧ l.prod = w := by
  refine ⟨fun w hw => ⟨len_lower gens ℓ Wp h0 hdown _ w hw rfl, ?_⟩, fun w => ⟨fun hw => ?_, ?_⟩⟩
  · intro l hl hp
    have := (len_upper gens ℓ Wp h1 h0 hstep l hl).2
    rw [hp] at this; exact this
  · obtain ⟨l, h1, -, h3⟩ := len_lower gens ℓ Wp h0 hdown _ w hw rfl
    exact ⟨l, h1, h3⟩
  · rintro ⟨l, hl, rfl⟩; exact (len_upper gens ℓ Wp h1 h0 hstep l hl).1

/-- Palindromes lie in any list containing `gens` and closed under `x ↦ a x a`. -/
theorem pal_mem (Pl : List G) (hg : ∀ a ∈ gens, a ∈ Pl)
    (hc : ∀ a ∈ gens, ∀ x ∈ Pl, a * x * a ∈ Pl) {p : G} (hp : Palindrome gens p) : p ∈ Pl := by
  obtain ⟨l, hl, hpal, rfl⟩ := hp
  induction hpal with
  | single a => simpa using hg a (hl a (by simp))
  | cons a l _ ih =>
    have ha : a ∈ gens := hl a (by simp)
    have := hc a ha _ (ih (fun x hx => hl x (by simp [hx])))
    simpa [List.prod_append, mul_assoc] using this

/-- Down-closed lists contain left-weak downsets. -/
theorem downL (S : List G) (hS : ∀ b ∈ S, ∀ g ∈ gens, ℓ b = ℓ (g⁻¹ * b) + 1 → g⁻¹ * b ∈ S)
    {z x : G} (hx : x ∈ S) (h : leLW gens ℓ z x) : z ∈ S := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact hx
  | head hzc _ ih =>
    obtain ⟨g, hg, rfl, hl⟩ := hzc
    have := hS _ ih g hg (by simpa using hl)
    simpa using this

theorem downR (S : List G) (hS : ∀ b ∈ S, ∀ g ∈ gens, ℓ b = ℓ (b * g⁻¹) + 1 → b * g⁻¹ ∈ S)
    {z x : G} (hx : x ∈ S) (h : leRW gens ℓ z x) : z ∈ S := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact hx
  | head hzc _ ih =>
    obtain ⟨g, hg, rfl, hl⟩ := hzc
    have := hS _ ih g hg (by simpa using hl)
    simpa using this

theorem downS (Pl : List G) (hP : ∀ p, Palindrome gens p → p ∈ Pl)
    (S : List G) (hS : ∀ b ∈ S, ∀ p ∈ Pl, ℓ (p⁻¹ * b) < ℓ b → p⁻¹ * b ∈ S)
    {z x : G} (hx : x ∈ S) (h : leLS gens ℓ z x) : z ∈ S := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact hx
  | head hzc _ ih =>
    obtain ⟨p, hp, rfl, hl⟩ := hzc
    have := hS _ ih p (hP p hp) (by simpa using hl)
    simpa using this

theorem upS (Pl : List G) (hP : ∀ p, Palindrome gens p → p ∈ Pl)
    (S : List G) (hS : ∀ a ∈ S, ∀ p ∈ Pl, ℓ a < ℓ (p * a) → p * a ∈ S)
    {z x : G} (hx : x ∈ S) (h : leLS gens ℓ x z) : z ∈ S := by
  induction h with
  | refl => exact hx
  | tail _ hbc ih =>
    obtain ⟨p, hp, rfl, hl⟩ := hbc
    exact hS _ ih p (hP p hp) hl

theorem leLS_mono {a b : G} (h : leLS gens ℓ a b) : a = b ∨ ℓ a < ℓ b := by
  induction h with
  | refl => left; rfl
  | tail _ hbc ih =>
    obtain ⟨p, -, rfl, hl⟩ := hbc
    rcases ih with rfl | h
    · right; exact hl
    · right; omega

/-- A strong step raising the length by one is a cover. -/
theorem cover_of_step {a b : G} (hab : covS gens ℓ a b) (hl : ℓ b = ℓ a + 1) :
    IsCover (leLS gens ℓ) a b := by
  refine ⟨fun h => by subst h; omega, ReflTransGen.single hab, fun c hac hcb => ?_⟩
  rcases leLS_mono gens ℓ hac with h | h
  · left; exact h.symm
  rcases leLS_mono gens ℓ hcb with h' | h'
  · right; exact h'
  · omega

theorem leLW_mono {a b : G} (h : leLW gens ℓ a b) : a = b ∨ ℓ a < ℓ b := by
  induction h with
  | refl => left; rfl
  | tail _ hbc ih =>
    obtain ⟨g, -, rfl, hl⟩ := hbc
    rcases ih with rfl | h
    · right; omega
    · right; omega

theorem leRW_mono {a b : G} (h : leRW gens ℓ a b) : a = b ∨ ℓ a < ℓ b := by
  induction h with
  | refl => left; rfl
  | tail _ hbc ih =>
    obtain ⟨g, -, rfl, hl⟩ := hbc
    rcases ih with rfl | h
    · right; omega
    · right; omega

theorem coverL_of_step {a b : G} (hab : covL gens ℓ a b) : IsCover (leLW gens ℓ) a b := by
  have hl := hab.choose_spec.2.2
  refine ⟨fun h => by subst h; omega, ReflTransGen.single hab, fun c hac hcb => ?_⟩
  rcases leLW_mono gens ℓ hac with h | h
  · left; exact h.symm
  rcases leLW_mono gens ℓ hcb with h' | h'
  · right; exact h'
  · omega

theorem coverR_of_step {a b : G} (hab : covR gens ℓ a b) : IsCover (leRW gens ℓ) a b := by
  have hl := hab.choose_spec.2.2
  refine ⟨fun h => by subst h; omega, ReflTransGen.single hab, fun c hac hcb => ?_⟩
  rcases leRW_mono gens ℓ hac with h | h
  · left; exact h.symm
  rcases leRW_mono gens ℓ hcb with h' | h'
  · right; exact h'
  · omega

theorem upL (S : List G) (hS : ∀ a ∈ S, ∀ g ∈ gens, ℓ (g * a) = ℓ a + 1 → g * a ∈ S)
    {z x : G} (hx : x ∈ S) (h : leLW gens ℓ x z) : z ∈ S := by
  induction h with
  | refl => exact hx
  | tail _ hbc ih =>
    obtain ⟨g, hg, rfl, hl⟩ := hbc
    exact hS _ ih g hg hl

theorem upR (S : List G) (hS : ∀ a ∈ S, ∀ g ∈ gens, ℓ (a * g) = ℓ a + 1 → a * g ∈ S)
    {z x : G} (hx : x ∈ S) (h : leRW gens ℓ x z) : z ∈ S := by
  induction h with
  | refl => exact hx
  | tail _ hbc ih =>
    obtain ⟨g, hg, rfl, hl⟩ := hbc
    exact hS _ ih g hg hl

end Gen
end BRR

set_option maxRecDepth 20000

namespace A3
open Equiv BRR Relation
/-- Type `A₃` realised as `S₄` with the adjacent transpositions `s₁, s₂, s₃`; the
distinguished generator is the middle node `s₀ := s₂` (not evenly-laced). -/
abbrev G := Perm (Fin 4)
def s1 : G := swap 0 1
def s2 : G := swap 1 2
def s3 : G := swap 2 3
def s0 : G := s2
/-- Bourbaki's generators `r_s = s₀ s` of the alternating subgroup. -/
def r1 : G := s0 * s1
def r3 : G := s0 * s3
def gens : List G := [r1, r3, r1⁻¹, r3⁻¹]
def w0 : G := 1
def w1 : G := r1
def w2 : G := r3
def w3 : G := r1⁻¹
def w4 : G := r3⁻¹
def w5 : G := r1 * r3
def w6 : G := r3 * r1
def w7 : G := r3 * r1⁻¹
def w8 : G := r1⁻¹ * r3⁻¹
def w9 : G := r3⁻¹ * r1
def w10 : G := r3⁻¹ * r1⁻¹
def w11 : G := r1 * r3 * r1
def Wp : List G := [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11]
def tbl : List (G × ℕ) := [(w0, 0), (w1, 1), (w2, 1), (w3, 1), (w4, 1), (w5, 2), (w6, 2), (w7, 2), (w8, 2), (w9, 2), (w10, 2), (w11, 3)]
def ell (w : G) : ℕ := ((tbl.find? (fun q => decide (q.1 = w))).map Prod.snd).getD 0
def Pl : List G := [w1, w2, w3, w4, w0, w11]

theorem tt1 : (1 : G) ∈ Wp := by decide
theorem tt0 : ell 1 = 0 := by decide
theorem tstep : ∀ w ∈ Wp, ∀ g ∈ gens, g * w ∈ Wp ∧ ell (g * w) ≤ ell w + 1 := by decide +kernel
theorem tdown : ∀ w ∈ Wp, w ≠ 1 → ∃ g ∈ gens, ∃ v ∈ Wp, w = g * v ∧ ell w = ell v + 1 := by
  decide +kernel

/-- `ell` is the length function `ℓ_{R ∪ R⁻¹}` on `W⁺`, and `Wp` lists `W⁺`. -/
theorem ell_spec : (∀ w ∈ Wp, IsWordLen gens w (ell w)) ∧
    ∀ w, w ∈ Wp ↔ ∃ l : List G, (∀ x ∈ l, x ∈ gens) ∧ l.prod = w :=
  len_spec gens ell Wp tt1 tt0 tstep tdown

/-- `Pl` lists exactly the palindromes. -/
theorem pal_of_mem : ∀ p ∈ Pl, Palindrome gens p := by
  intro p hp
  simp only [Pl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  exacts [⟨[r1], by decide +kernel, IsPal.single r1, by decide +kernel⟩, ⟨[r3], by decide +kernel, IsPal.single r3, by decide +kernel⟩, ⟨[r1⁻¹], by decide +kernel, IsPal.single r1⁻¹, by decide +kernel⟩, ⟨[r3⁻¹], by decide +kernel, IsPal.single r3⁻¹, by decide +kernel⟩, ⟨r1 :: ([r1] ++ [r1]), by decide +kernel, (IsPal.cons r1 [r1] (IsPal.single r1)), by decide +kernel⟩, ⟨r3 :: ([r1] ++ [r3]), by decide +kernel, (IsPal.cons r3 [r1] (IsPal.single r1)), by decide +kernel⟩]

theorem mem_of_pal : ∀ p, Palindrome gens p → p ∈ Pl := fun _ hp =>
  pal_mem gens Pl (by decide) (by decide +kernel) hp

theorem pal_iff (p : G) : Palindrome gens p ↔ p ∈ Pl := ⟨mem_of_pal p, pal_of_mem p⟩

theorem names_A3 : r1⁻¹ * r3 = r3⁻¹ * r1 ∧ r1 * r3 * r1 = r3 * r1 * r3 ∧ w11 = r1 * r3 * r1 := by decide

theorem dnL1 {z : G} (h : leLW gens ell z w7) : z ∈ [w0, w3, w4, w7] :=
  downL gens ell _ (by decide +kernel) (by decide) h

theorem dnL2 {z : G} (h : leLW gens ell z w11) : z ∈ [w0, w1, w2, w3, w4, w5, w6, w8, w10, w11] :=
  downL gens ell _ (by decide +kernel) (by decide) h

theorem dnL3 {z : G} (h : leLW gens ell z w0) : z ∈ [w0] :=
  downL gens ell _ (by decide +kernel) (by decide) h

theorem dnL4 {z : G} (h : leLW gens ell z w3) : z ∈ [w0, w3] :=
  downL gens ell _ (by decide +kernel) (by decide) h

theorem dnL5 {z : G} (h : leLW gens ell z w4) : z ∈ [w0, w4] :=
  downL gens ell _ (by decide +kernel) (by decide) h

/-- **Question 2.6.4: no.** The left weak order is not a meet semilattice:
`w7` and `w11` have no greatest lower bound. -/
theorem q264_false_A3 : ¬ ∃ m, leLW gens ell m w7 ∧ leLW gens ell m w11 ∧
    ∀ z, leLW gens ell z w7 → leLW gens ell z w11 → leLW gens ell z m := by
  rintro ⟨m, hmx, hmy, hmax⟩
  have hm := dnL1 hmx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · have := dnL3 (hmax w4 (ReflTransGen.head (b := w7) ⟨r1, by decide, by decide, by decide⟩ ReflTransGen.refl)
      (ReflTransGen.head (b := w8) ⟨r1⁻¹, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w11) ⟨r3⁻¹, by decide, by decide, by decide⟩ ReflTransGen.refl))); revert this; decide
  · have := dnL4 (hmax w4 (ReflTransGen.head (b := w7) ⟨r1, by decide, by decide, by decide⟩ ReflTransGen.refl)
      (ReflTransGen.head (b := w8) ⟨r1⁻¹, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w11) ⟨r3⁻¹, by decide, by decide, by decide⟩ ReflTransGen.refl))); revert this; decide
  · have := dnL5 (hmax w3 (ReflTransGen.head (b := w7) ⟨r3, by decide, by decide, by decide⟩ ReflTransGen.refl)
      (ReflTransGen.head (b := w10) ⟨r3⁻¹, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w11) ⟨r1⁻¹, by decide, by decide, by decide⟩ ReflTransGen.refl))); revert this; decide
  · have := dnL2 hmy; revert this; decide

theorem dnR6 {z : G} (h : leRW gens ell z w11) : z ∈ [w0, w1, w2, w3, w4, w5, w6, w8, w10, w11] :=
  downR gens ell _ (by decide +kernel) (by decide) h

/-- **Question 2.6.2: no.** `P_L(v) ⊆ P_L(u)` but `v ≰_RW u`. -/
theorem q262_false_A3 : PL gens ell w7 ⊆ PL gens ell w11 ∧ ¬ leRW gens ell w7 w11 := by
  refine ⟨fun p ⟨hp, hl⟩ => ⟨hp, ?_⟩, fun h => ?_⟩
  · have key : ∀ q ∈ Pl, ell (q * w7) < ell w7 → ell (q * w11) < ell w11 := by
      decide +kernel
    exact key p (mem_of_pal p hp) hl
  · have := dnR6 h; revert this; decide

theorem upL7 {z : G} (h : leLW gens ell w7 z) : z ∈ [w7] :=
  upL gens ell _ (by decide +kernel) (by decide) h

def chainA3L1 : List G := [w0, w4, w7]
theorem chainA3L1_max : IsMaxChain (leLW gens ell) chainA3L1 := by
  refine ⟨?_, ⟨w0, rfl, fun z h => by simpa using dnL3 h⟩, ⟨w7, rfl, fun z h => by simpa using upL7 h⟩⟩
  exact List.IsChain.cons_cons (coverL_of_step gens ell ⟨r3⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverL_of_step gens ell ⟨r1, by decide, by decide, by decide⟩)
      (List.IsChain.singleton _))

theorem upL8 {z : G} (h : leLW gens ell w11 z) : z ∈ [w11] :=
  upL gens ell _ (by decide +kernel) (by decide) h

def chainA3L2 : List G := [w0, w4, w8, w11]
theorem chainA3L2_max : IsMaxChain (leLW gens ell) chainA3L2 := by
  refine ⟨?_, ⟨w0, rfl, fun z h => by simpa using dnL3 h⟩, ⟨w11, rfl, fun z h => by simpa using upL8 h⟩⟩
  exact List.IsChain.cons_cons (coverL_of_step gens ell ⟨r3⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverL_of_step gens ell ⟨r1⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverL_of_step gens ell ⟨r3⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.singleton _)))

theorem upR9 {z : G} (h : leRW gens ell w9 z) : z ∈ [w9] :=
  upR gens ell _ (by decide +kernel) (by decide) h

theorem dnR10 {z : G} (h : leRW gens ell z w0) : z ∈ [w0] :=
  downR gens ell _ (by decide +kernel) (by decide) h

def chainA3R1 : List G := [w0, w4, w9]
theorem chainA3R1_max : IsMaxChain (leRW gens ell) chainA3R1 := by
  refine ⟨?_, ⟨w0, rfl, fun z h => by simpa using dnR10 h⟩, ⟨w9, rfl, fun z h => by simpa using upR9 h⟩⟩
  exact List.IsChain.cons_cons (coverR_of_step gens ell ⟨r3⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverR_of_step gens ell ⟨r1, by decide, by decide, by decide⟩)
      (List.IsChain.singleton _))

theorem upR11 {z : G} (h : leRW gens ell w11 z) : z ∈ [w11] :=
  upR gens ell _ (by decide +kernel) (by decide) h

def chainA3R2 : List G := [w0, w4, w10, w11]
theorem chainA3R2_max : IsMaxChain (leRW gens ell) chainA3R2 := by
  refine ⟨?_, ⟨w0, rfl, fun z h => by simpa using dnR10 h⟩, ⟨w11, rfl, fun z h => by simpa using upR11 h⟩⟩
  exact List.IsChain.cons_cons (coverR_of_step gens ell ⟨r3⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverR_of_step gens ell ⟨r1⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverR_of_step gens ell ⟨r3⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.singleton _)))

theorem upS12 {z : G} (h : leLS gens ell w7 z) : z ∈ [w7] :=
  upS gens ell Pl mem_of_pal _ (by decide +kernel) (by decide) h

theorem dnS13 {z : G} (h : leLS gens ell z w0) : z ∈ [w0] :=
  downS gens ell Pl mem_of_pal _ (by decide +kernel) (by decide) h

def chainA3S1 : List G := [w0, w4, w7]
theorem chainA3S1_max : IsMaxChain (leLS gens ell) chainA3S1 := by
  refine ⟨?_, ⟨w0, rfl, fun z h => by simpa using dnS13 h⟩, ⟨w7, rfl, fun z h => by simpa using upS12 h⟩⟩
  exact List.IsChain.cons_cons (cover_of_step gens ell ⟨w4, pal_of_mem _ (by decide), by decide, by decide⟩ (by decide))
      (List.IsChain.cons_cons (cover_of_step gens ell ⟨w1, pal_of_mem _ (by decide), by decide, by decide⟩ (by decide))
      (List.IsChain.singleton _))

theorem upS14 {z : G} (h : leLS gens ell w11 z) : z ∈ [w11] :=
  upS gens ell Pl mem_of_pal _ (by decide +kernel) (by decide) h

def chainA3S2 : List G := [w0, w4, w6, w11]
theorem chainA3S2_max : IsMaxChain (leLS gens ell) chainA3S2 := by
  refine ⟨?_, ⟨w0, rfl, fun z h => by simpa using dnS13 h⟩, ⟨w11, rfl, fun z h => by simpa using upS14 h⟩⟩
  exact List.IsChain.cons_cons (cover_of_step gens ell ⟨w4, pal_of_mem _ (by decide), by decide, by decide⟩ (by decide))
      (List.IsChain.cons_cons (cover_of_step gens ell ⟨w11, pal_of_mem _ (by decide), by decide, by decide⟩ (by decide))
      (List.IsChain.cons_cons (cover_of_step gens ell ⟨w1, pal_of_mem _ (by decide), by decide, by decide⟩ (by decide))
      (List.IsChain.singleton _)))

/-- **Question 2.6.3: no**, already in `A₃` (middle `s₀`): each of the left weak, right weak and
left strong orders has maximal chains of two different lengths. -/
theorem q263_false_A3 :
    (IsMaxChain (leLW gens ell) chainA3L1 ∧ IsMaxChain (leLW gens ell) chainA3L2 ∧ chainA3L1.length ≠ chainA3L2.length) ∧
    (IsMaxChain (leRW gens ell) chainA3R1 ∧ IsMaxChain (leRW gens ell) chainA3R2 ∧ chainA3R1.length ≠ chainA3R2.length) ∧
    (IsMaxChain (leLS gens ell) chainA3S1 ∧ IsMaxChain (leLS gens ell) chainA3S2 ∧ chainA3S1.length ≠ chainA3S2.length) :=
  ⟨⟨chainA3L1_max, chainA3L2_max, by decide⟩, ⟨chainA3R1_max, chainA3R2_max, by decide⟩,
    ⟨chainA3S1_max, chainA3S2_max, by decide⟩⟩

theorem upLfig {z : G} (h : leLW gens ell w9 z) : z ∈ [w9] :=
  upL gens ell _ (by decide +kernel) (by decide) h
theorem upSfig {z : G} (h : leLS gens ell w9 z) : z ∈ [w9] :=
  upS gens ell Pl mem_of_pal _ (by decide +kernel) (by decide) h
/-- The paper's Figure 2.2 (`A₃`, `s₀` the middle node, its `r₂` is our `r₃`) draws solid edges
from `r₁⁻¹r₂ = r₂⁻¹r₁` (our `w9`) and from `r₂r₁⁻¹ = r₁r₂⁻¹` (our `w7`) up to the top `w11`.
Neither relation holds in the left weak or the left strong order. -/
theorem fig22_edges : (w9 = r1⁻¹ * r3 ∧ w9 = r3⁻¹ * r1 ∧ w7 = r3 * r1⁻¹ ∧ w7 = r1 * r3⁻¹) ∧
    ¬ leLW gens ell w9 w11 ∧ ¬ leLS gens ell w9 w11 ∧
    ¬ leLW gens ell w7 w11 ∧ ¬ leLS gens ell w7 w11 := by
  refine ⟨by decide, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := upLfig h; revert this; decide
  · have := upSfig h; revert this; decide
  · have := upL7 h; revert this; decide
  · have := upS12 h; revert this; decide

end A3

namespace B3
open Equiv BRR Relation
/-- Type `B₃` realised as the signed permutations of `{±1, ±2, ±3}`, i.e. permutations of
`Fin 6` (`i` stands for `+(i+1)`, `i+3` for `-(i+1)`): `t₀` changes the sign of the first
coordinate, `t₁, t₂` swap neighbouring coordinates, so `m(t₀,t₁) = 4`, `m(t₁,t₂) = 3`,
`m(t₀,t₂) = 2`. The distinguished generator is the end node `s₀ := t₂` (`m(t₁,t₂) = 3`, so
it is not evenly-laced). -/
abbrev G := Perm (Fin 6)
def t0 : G := swap 0 3
def t1 : G := swap 0 1 * swap 3 4
def t2 : G := swap 1 2 * swap 4 5
def s0 : G := t2
/-- Bourbaki's generators `r_s = s₀ s` of the alternating subgroup. -/
def a : G := s0 * t0
def b : G := s0 * t1
def gens : List G := [a, b, a⁻¹, b⁻¹]
def w0 : G := 1
def w1 : G := a
def w2 : G := b
def w3 : G := b⁻¹
def w4 : G := a * b
def w5 : G := a * b⁻¹
def w6 : G := b * a
def w7 : G := b⁻¹ * a
def w8 : G := a * b * a
def w9 : G := a * b⁻¹ * a
def w10 : G := b * a * b
def w11 : G := b * a * b⁻¹
def w12 : G := b⁻¹ * a * b
def w13 : G := b⁻¹ * a * b⁻¹
def w14 : G := a * b * a * b⁻¹
def w15 : G := a * b⁻¹ * a * b
def w16 : G := b * a * b * a
def w17 : G := b * a * b⁻¹ * a
def w18 : G := b⁻¹ * a * b * a
def w19 : G := b⁻¹ * a * b⁻¹ * a
def w20 : G := a * b * a * b⁻¹ * a
def w21 : G := a * b⁻¹ * a * b * a
def w22 : G := b * a * b⁻¹ * a * b
def w23 : G := b * a * b⁻¹ * a * b * a
def Wp : List G := [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23]
def tbl : List (G × ℕ) := [(w0, 0), (w1, 1), (w2, 1), (w3, 1), (w4, 2), (w5, 2), (w6, 2), (w7, 2), (w8, 3), (w9, 3), (w10, 3), (w11, 3), (w12, 3), (w13, 3), (w14, 4), (w15, 4), (w16, 4), (w17, 4), (w18, 4), (w19, 4), (w20, 5), (w21, 5), (w22, 5), (w23, 6)]
def ell (w : G) : ℕ := ((tbl.find? (fun q => decide (q.1 = w))).map Prod.snd).getD 0
def Pl : List G := [w1, w2, w3, w10, w13, w8, w0, w9, w22]

theorem tt1 : (1 : G) ∈ Wp := by decide
theorem tt0 : ell 1 = 0 := by decide
theorem tstep : ∀ w ∈ Wp, ∀ g ∈ gens, g * w ∈ Wp ∧ ell (g * w) ≤ ell w + 1 := by decide +kernel
theorem tdown : ∀ w ∈ Wp, w ≠ 1 → ∃ g ∈ gens, ∃ v ∈ Wp, w = g * v ∧ ell w = ell v + 1 := by
  decide +kernel

/-- `ell` is the length function `ℓ_{R ∪ R⁻¹}` on `W⁺`, and `Wp` lists `W⁺`. -/
theorem ell_spec : (∀ w ∈ Wp, IsWordLen gens w (ell w)) ∧
    ∀ w, w ∈ Wp ↔ ∃ l : List G, (∀ x ∈ l, x ∈ gens) ∧ l.prod = w :=
  len_spec gens ell Wp tt1 tt0 tstep tdown

/-- `Pl` lists exactly the palindromes. -/
theorem pal_of_mem : ∀ p ∈ Pl, Palindrome gens p := by
  intro p hp
  simp only [Pl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [⟨[a], by decide +kernel, IsPal.single a, by decide +kernel⟩, ⟨[b], by decide +kernel, IsPal.single b, by decide +kernel⟩, ⟨[b⁻¹], by decide +kernel, IsPal.single b⁻¹, by decide +kernel⟩, ⟨b :: ([a] ++ [b]), by decide +kernel, (IsPal.cons b [a] (IsPal.single a)), by decide +kernel⟩, ⟨b⁻¹ :: ([a] ++ [b⁻¹]), by decide +kernel, (IsPal.cons b⁻¹ [a] (IsPal.single a)), by decide +kernel⟩, ⟨a :: ([b] ++ [a]), by decide +kernel, (IsPal.cons a [b] (IsPal.single b)), by decide +kernel⟩, ⟨b :: ([b] ++ [b]), by decide +kernel, (IsPal.cons b [b] (IsPal.single b)), by decide +kernel⟩, ⟨a :: ([b⁻¹] ++ [a]), by decide +kernel, (IsPal.cons a [b⁻¹] (IsPal.single b⁻¹)), by decide +kernel⟩, ⟨b⁻¹ :: ([a, b, a] ++ [b⁻¹]), by decide +kernel, (IsPal.cons b⁻¹ [a, b, a] ((IsPal.cons a [b] (IsPal.single b)))), by decide +kernel⟩]

theorem mem_of_pal : ∀ p, Palindrome gens p → p ∈ Pl := fun _ hp =>
  pal_mem gens Pl (by decide) (by decide +kernel) hp

theorem pal_iff (p : G) : Palindrome gens p ↔ p ∈ Pl := ⟨mem_of_pal p, pal_of_mem p⟩

/-- **Question 2.5.7: no.** `P_L` does not determine the element. -/
theorem q257_false_B3 : w20 ≠ w21 ∧ PL gens ell w20 = PL gens ell w21 := by
  refine ⟨by decide, Set.ext fun p => ⟨fun ⟨hp, hl⟩ => ⟨hp, ?_⟩, fun ⟨hp, hl⟩ => ⟨hp, ?_⟩⟩⟩
  · have key : ∀ q ∈ Pl, ell (q * w20) < ell w20 → ell (q * w21) < ell w21 := by
      decide +kernel
    exact key p (mem_of_pal p hp) hl
  · have key : ∀ q ∈ Pl, ell (q * w21) < ell w21 → ell (q * w20) < ell w20 := by
      decide +kernel
    exact key p (mem_of_pal p hp) hl

theorem dnL1 {z : G} (h : leLW gens ell z w16) : z ∈ [w0, w1, w3, w5, w6, w8, w13, w16] :=
  downL gens ell _ (by decide +kernel) (by decide) h

theorem dnL2 {z : G} (h : leLW gens ell z w23) : z ∈ [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w11, w12, w14, w15, w17, w18, w20, w21, w22, w23] :=
  downL gens ell _ (by decide +kernel) (by decide) h

theorem dnL3 {z : G} (h : leLW gens ell z w0) : z ∈ [w0] :=
  downL gens ell _ (by decide +kernel) (by decide) h

theorem dnL4 {z : G} (h : leLW gens ell z w1) : z ∈ [w0, w1] :=
  downL gens ell _ (by decide +kernel) (by decide) h

theorem dnL5 {z : G} (h : leLW gens ell z w3) : z ∈ [w0, w3] :=
  downL gens ell _ (by decide +kernel) (by decide) h

theorem dnL6 {z : G} (h : leLW gens ell z w5) : z ∈ [w0, w3, w5] :=
  downL gens ell _ (by decide +kernel) (by decide) h

theorem dnL7 {z : G} (h : leLW gens ell z w6) : z ∈ [w0, w1, w6] :=
  downL gens ell _ (by decide +kernel) (by decide) h

theorem dnL8 {z : G} (h : leLW gens ell z w8) : z ∈ [w0, w1, w6, w8] :=
  downL gens ell _ (by decide +kernel) (by decide) h

/-- **Question 2.6.4: no.** The left weak order is not a meet semilattice:
`w16` and `w23` have no greatest lower bound. -/
theorem q264_false_B3 : ¬ ∃ m, leLW gens ell m w16 ∧ leLW gens ell m w23 ∧
    ∀ z, leLW gens ell z w16 → leLW gens ell z w23 → leLW gens ell z m := by
  rintro ⟨m, hmx, hmy, hmax⟩
  have hm := dnL1 hmx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have := dnL3 (hmax w3 (ReflTransGen.head (b := w5) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w13) ⟨b⁻¹, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w16) ⟨a, by decide, by decide, by decide⟩ ReflTransGen.refl)))
      (ReflTransGen.head (b := w5) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w11) ⟨b, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w14) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w22) ⟨b⁻¹, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w23) ⟨a, by decide, by decide, by decide⟩ ReflTransGen.refl)))))); revert this; decide
  · have := dnL4 (hmax w3 (ReflTransGen.head (b := w5) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w13) ⟨b⁻¹, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w16) ⟨a, by decide, by decide, by decide⟩ ReflTransGen.refl)))
      (ReflTransGen.head (b := w5) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w11) ⟨b, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w14) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w22) ⟨b⁻¹, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w23) ⟨a, by decide, by decide, by decide⟩ ReflTransGen.refl)))))); revert this; decide
  · have := dnL5 (hmax w1 (ReflTransGen.head (b := w6) ⟨b, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w8) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w16) ⟨b, by decide, by decide, by decide⟩ ReflTransGen.refl)))
      (ReflTransGen.head (b := w6) ⟨b, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w8) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w18) ⟨b⁻¹, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w21) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w23) ⟨b, by decide, by decide, by decide⟩ ReflTransGen.refl)))))); revert this; decide
  · have := dnL6 (hmax w1 (ReflTransGen.head (b := w6) ⟨b, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w8) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w16) ⟨b, by decide, by decide, by decide⟩ ReflTransGen.refl)))
      (ReflTransGen.head (b := w6) ⟨b, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w8) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w18) ⟨b⁻¹, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w21) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w23) ⟨b, by decide, by decide, by decide⟩ ReflTransGen.refl)))))); revert this; decide
  · have := dnL7 (hmax w3 (ReflTransGen.head (b := w5) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w13) ⟨b⁻¹, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w16) ⟨a, by decide, by decide, by decide⟩ ReflTransGen.refl)))
      (ReflTransGen.head (b := w5) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w11) ⟨b, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w14) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w22) ⟨b⁻¹, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w23) ⟨a, by decide, by decide, by decide⟩ ReflTransGen.refl)))))); revert this; decide
  · have := dnL8 (hmax w3 (ReflTransGen.head (b := w5) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w13) ⟨b⁻¹, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w16) ⟨a, by decide, by decide, by decide⟩ ReflTransGen.refl)))
      (ReflTransGen.head (b := w5) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w11) ⟨b, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w14) ⟨a, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w22) ⟨b⁻¹, by decide, by decide, by decide⟩ (ReflTransGen.head (b := w23) ⟨a, by decide, by decide, by decide⟩ ReflTransGen.refl)))))); revert this; decide
  · have := dnL2 hmy; revert this; decide
  · have := dnL2 hmy; revert this; decide

theorem dnR9 {z : G} (h : leRW gens ell z w21) : z ∈ [w0, w1, w5, w9, w15, w21] :=
  downR gens ell _ (by decide +kernel) (by decide) h

/-- **Question 2.6.2: no.** `P_L(v) ⊆ P_L(u)` but `v ≰_RW u`. -/
theorem q262_false_B3 : PL gens ell w4 ⊆ PL gens ell w21 ∧ ¬ leRW gens ell w4 w21 := by
  refine ⟨fun p ⟨hp, hl⟩ => ⟨hp, ?_⟩, fun h => ?_⟩
  · have key : ∀ q ∈ Pl, ell (q * w4) < ell w4 → ell (q * w21) < ell w21 := by
      decide +kernel
    exact key p (mem_of_pal p hp) hl
  · have := dnR9 h; revert this; decide

theorem upL10 {z : G} (h : leLW gens ell w16 z) : z ∈ [w16] :=
  upL gens ell _ (by decide +kernel) (by decide) h

def chainB3L1 : List G := [w0, w3, w5, w13, w16]
theorem chainB3L1_max : IsMaxChain (leLW gens ell) chainB3L1 := by
  refine ⟨?_, ⟨w0, rfl, fun z h => by simpa using dnL3 h⟩, ⟨w16, rfl, fun z h => by simpa using upL10 h⟩⟩
  exact List.IsChain.cons_cons (coverL_of_step gens ell ⟨b⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverL_of_step gens ell ⟨a, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverL_of_step gens ell ⟨b⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverL_of_step gens ell ⟨a, by decide, by decide, by decide⟩)
      (List.IsChain.singleton _))))

theorem upL11 {z : G} (h : leLW gens ell w23 z) : z ∈ [w23] :=
  upL gens ell _ (by decide +kernel) (by decide) h

def chainB3L2 : List G := [w0, w3, w5, w11, w14, w22, w23]
theorem chainB3L2_max : IsMaxChain (leLW gens ell) chainB3L2 := by
  refine ⟨?_, ⟨w0, rfl, fun z h => by simpa using dnL3 h⟩, ⟨w23, rfl, fun z h => by simpa using upL11 h⟩⟩
  exact List.IsChain.cons_cons (coverL_of_step gens ell ⟨b⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverL_of_step gens ell ⟨a, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverL_of_step gens ell ⟨b, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverL_of_step gens ell ⟨a, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverL_of_step gens ell ⟨b⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverL_of_step gens ell ⟨a, by decide, by decide, by decide⟩)
      (List.IsChain.singleton _))))))

theorem upR12 {z : G} (h : leRW gens ell w19 z) : z ∈ [w19] :=
  upR gens ell _ (by decide +kernel) (by decide) h

theorem dnR13 {z : G} (h : leRW gens ell z w0) : z ∈ [w0] :=
  downR gens ell _ (by decide +kernel) (by decide) h

def chainB3R1 : List G := [w0, w3, w7, w13, w19]
theorem chainB3R1_max : IsMaxChain (leRW gens ell) chainB3R1 := by
  refine ⟨?_, ⟨w0, rfl, fun z h => by simpa using dnR13 h⟩, ⟨w19, rfl, fun z h => by simpa using upR12 h⟩⟩
  exact List.IsChain.cons_cons (coverR_of_step gens ell ⟨b⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverR_of_step gens ell ⟨a, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverR_of_step gens ell ⟨b⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverR_of_step gens ell ⟨a, by decide, by decide, by decide⟩)
      (List.IsChain.singleton _))))

theorem upR14 {z : G} (h : leRW gens ell w23 z) : z ∈ [w23] :=
  upR gens ell _ (by decide +kernel) (by decide) h

def chainB3R2 : List G := [w0, w3, w7, w12, w18, w22, w23]
theorem chainB3R2_max : IsMaxChain (leRW gens ell) chainB3R2 := by
  refine ⟨?_, ⟨w0, rfl, fun z h => by simpa using dnR13 h⟩, ⟨w23, rfl, fun z h => by simpa using upR14 h⟩⟩
  exact List.IsChain.cons_cons (coverR_of_step gens ell ⟨b⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverR_of_step gens ell ⟨a, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverR_of_step gens ell ⟨b, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverR_of_step gens ell ⟨a, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverR_of_step gens ell ⟨b⁻¹, by decide, by decide, by decide⟩)
      (List.IsChain.cons_cons (coverR_of_step gens ell ⟨a, by decide, by decide, by decide⟩)
      (List.IsChain.singleton _))))))

theorem upS15 {z : G} (h : leLS gens ell w16 z) : z ∈ [w16, w23] :=
  upS gens ell Pl mem_of_pal _ (by decide +kernel) (by decide) h

theorem dnS16 {z : G} (h : leLS gens ell z w23) : z ∈ [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23] :=
  downS gens ell Pl mem_of_pal _ (by decide +kernel) (by decide) h

theorem jump17 : IsCover (leLS gens ell) w16 w23 := by
  refine ⟨by decide, ReflTransGen.single ⟨w10, pal_of_mem _ (by decide), by decide, by decide⟩, fun z h1 h2 => ?_⟩
  have key : ∀ q ∈ [w16, w23], q ∈ [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23] → q = w16 ∨ q = w23 := by decide +kernel
  exact key z (upS15 h1) (dnS16 h2)

theorem upS18 {z : G} (h : leLS gens ell w23 z) : z ∈ [w23] :=
  upS gens ell Pl mem_of_pal _ (by decide +kernel) (by decide) h

theorem dnS19 {z : G} (h : leLS gens ell z w0) : z ∈ [w0] :=
  downS gens ell Pl mem_of_pal _ (by decide +kernel) (by decide) h

def chainB3S1 : List G := [w0, w3, w5, w8, w16, w23]
theorem chainB3S1_max : IsMaxChain (leLS gens ell) chainB3S1 := by
  refine ⟨?_, ⟨w0, rfl, fun z h => by simpa using dnS19 h⟩, ⟨w23, rfl, fun z h => by simpa using upS18 h⟩⟩
  exact List.IsChain.cons_cons (cover_of_step gens ell ⟨w3, pal_of_mem _ (by decide), by decide, by decide⟩ (by decide))
      (List.IsChain.cons_cons (cover_of_step gens ell ⟨w1, pal_of_mem _ (by decide), by decide, by decide⟩ (by decide))
      (List.IsChain.cons_cons (cover_of_step gens ell ⟨w13, pal_of_mem _ (by decide), by decide, by decide⟩ (by decide))
      (List.IsChain.cons_cons (cover_of_step gens ell ⟨w2, pal_of_mem _ (by decide), by decide, by decide⟩ (by decide))
      (List.IsChain.cons_cons (jump17)
      (List.IsChain.singleton _)))))

def chainB3S2 : List G := [w0, w3, w5, w11, w14, w21, w23]
theorem chainB3S2_max : IsMaxChain (leLS gens ell) chainB3S2 := by
  refine ⟨?_, ⟨w0, rfl, fun z h => by simpa using dnS19 h⟩, ⟨w23, rfl, fun z h => by simpa using upS18 h⟩⟩
  exact List.IsChain.cons_cons (cover_of_step gens ell ⟨w3, pal_of_mem _ (by decide), by decide, by decide⟩ (by decide))
      (List.IsChain.cons_cons (cover_of_step gens ell ⟨w1, pal_of_mem _ (by decide), by decide, by decide⟩ (by decide))
      (List.IsChain.cons_cons (cover_of_step gens ell ⟨w2, pal_of_mem _ (by decide), by decide, by decide⟩ (by decide))
      (List.IsChain.cons_cons (cover_of_step gens ell ⟨w1, pal_of_mem _ (by decide), by decide, by decide⟩ (by decide))
      (List.IsChain.cons_cons (cover_of_step gens ell ⟨w13, pal_of_mem _ (by decide), by decide, by decide⟩ (by decide))
      (List.IsChain.cons_cons (cover_of_step gens ell ⟨w2, pal_of_mem _ (by decide), by decide, by decide⟩ (by decide))
      (List.IsChain.singleton _))))))

theorem upS20 {z : G} (h : leLS gens ell w10 z) : z ∈ [w10, w19, w20, w22, w23] :=
  upS gens ell Pl mem_of_pal _ (by decide +kernel) (by decide) h

theorem dnS21 {z : G} (h : leLS gens ell z w20) : z ∈ [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w12, w15, w17, w20] :=
  downS gens ell Pl mem_of_pal _ (by decide +kernel) (by decide) h

theorem jump22 : IsCover (leLS gens ell) w10 w20 := by
  refine ⟨by decide, ReflTransGen.single ⟨w9, pal_of_mem _ (by decide), by decide, by decide⟩, fun z h1 h2 => ?_⟩
  have key : ∀ q ∈ [w10, w19, w20, w22, w23], q ∈ [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w12, w15, w17, w20] → q = w10 ∨ q = w20 := by decide +kernel
  exact key z (upS20 h1) (dnS21 h2)

/-- **Question 2.6.3: no.** Each of the three orders has maximal chains of two different
lengths, and the strong order has a cover along which `ℓ` rises by `2`. -/
theorem q263_false_B3 :
    (IsMaxChain (leLW gens ell) chainB3L1 ∧ IsMaxChain (leLW gens ell) chainB3L2 ∧ chainB3L1.length ≠ chainB3L2.length) ∧
    (IsMaxChain (leRW gens ell) chainB3R1 ∧ IsMaxChain (leRW gens ell) chainB3R2 ∧ chainB3R1.length ≠ chainB3R2.length) ∧
    (IsMaxChain (leLS gens ell) chainB3S1 ∧ IsMaxChain (leLS gens ell) chainB3S2 ∧ chainB3S1.length ≠ chainB3S2.length) ∧
    IsCover (leLS gens ell) w10 w20 ∧ ell w20 = ell w10 + 2 :=
  ⟨⟨chainB3L1_max, chainB3L2_max, by decide⟩, ⟨chainB3R1_max, chainB3R2_max, by decide⟩,
    ⟨chainB3S1_max, chainB3S2_max, by decide⟩, jump22, by decide⟩

/-- **All four questions fail for one Coxeter system and one choice of `s₀`:** `B₃` with `s₀` the
end node joined to its neighbour by `m = 3`. -/
theorem all_four_B3 :
    (w20 ≠ w21 ∧ PL gens ell w20 = PL gens ell w21) ∧
    (PL gens ell w4 ⊆ PL gens ell w21 ∧ ¬ leRW gens ell w4 w21) ∧
    (IsMaxChain (leLS gens ell) chainB3S1 ∧ IsMaxChain (leLS gens ell) chainB3S2 ∧ chainB3S1.length ≠ chainB3S2.length) ∧
    (¬ ∃ m, leLW gens ell m w16 ∧ leLW gens ell m w23 ∧
      ∀ z, leLW gens ell z w16 → leLW gens ell z w23 → leLW gens ell z m) :=
  ⟨q257_false_B3, q262_false_B3, q263_false_B3.2.2.1, q264_false_B3⟩

end B3


/-! ## The concrete groups are the Coxeter systems `A₃` and `B₃`

For each group we build the homomorphism `φ` from Mathlib's Coxeter group `MX.Group` (presented by
the Coxeter relations) to the concrete permutation group, sending the `i`-th simple reflection to
the `i`-th generator above. It is injective: every element of `MX.Group` is the product of one of
24 (resp. 48) explicit normal-form words (closure under left multiplication by the generators is
proved by explicit braid moves and cancellations in `MX.Group`), and these words have distinct images.
Hence `S₄` with `s₁, s₂, s₃` is a Coxeter system of type `A₃` (`A3Cox.coxA3`), and the subgroup of
`Perm (Fin 6)` generated by `t₀, t₁, t₂` is a Coxeter system of type `B₃` (`B3Cox.coxB3`). -/

namespace A3Cox
open Equiv

def MX : CoxeterMatrix (Fin 3) where
  M := !![1, 3, 2; 3, 1, 3; 2, 3, 1]
  off_diagonal := by intro i i'; fin_cases i <;> fin_cases i' <;> simp

abbrev cs : CoxeterSystem MX MX.Group := MX.toCoxeterSystem

def gen : Fin 3 → Perm (Fin 4) := ![A3.s1, A3.s2, A3.s3]

theorem liftable : MX.IsLiftable gen := by unfold CoxeterMatrix.IsLiftable; decide
noncomputable def φ : MX.Group →* Perm (Fin 4) := cs.lift ⟨gen, liftable⟩
theorem φ_word (l : List (Fin 3)) : φ (cs.wordProd l) = (l.map gen).prod := by
  induction l with
  | nil => simp [CoxeterSystem.wordProd]
  | cons i l ih => rw [cs.wordProd_cons, map_mul, ih, φ, cs.lift_apply_simple]; rfl
theorem st (x r r' y : List (Fin 3)) (h : cs.wordProd r = cs.wordProd r') :
    cs.wordProd (x ++ r ++ y) = cs.wordProd (x ++ r' ++ y) := by
  simp only [cs.wordProd_append, h]
theorem Rd (i : Fin 3) : cs.wordProd [i, i] = cs.wordProd [] := by
  simp only [CoxeterSystem.wordProd, List.map, List.prod_cons, List.prod_nil, mul_one]
  exact cs.simple_mul_simple_self i
theorem Rd0 : cs.wordProd [0, 0] = cs.wordProd [] := Rd 0
theorem Rd1 : cs.wordProd [1, 1] = cs.wordProd [] := Rd 1
theorem Rd2 : cs.wordProd [2, 2] = cs.wordProd [] := Rd 2

theorem B01 : cs.wordProd [1, 0, 1] = cs.wordProd [0, 1, 0] := by
  have h := cs.wordProd_braidWord_eq 0 1
  rwa [show CoxeterSystem.braidWord MX 0 1 = [1, 0, 1] by decide,
    show CoxeterSystem.braidWord MX 1 0 = [0, 1, 0] by decide] at h

theorem B02 : cs.wordProd [0, 2] = cs.wordProd [2, 0] := by
  have h := cs.wordProd_braidWord_eq 0 2
  rwa [show CoxeterSystem.braidWord MX 0 2 = [0, 2] by decide,
    show CoxeterSystem.braidWord MX 2 0 = [2, 0] by decide] at h

theorem B12 : cs.wordProd [2, 1, 2] = cs.wordProd [1, 2, 1] := by
  have h := cs.wordProd_braidWord_eq 1 2
  rwa [show CoxeterSystem.braidWord MX 1 2 = [2, 1, 2] by decide,
    show CoxeterSystem.braidWord MX 2 1 = [1, 2, 1] by decide] at h

def nfs : List (List (Fin 3)) := [[], [0], [1], [2], [0, 1], [0, 2], [1, 0], [1, 2], [2, 1], [0, 1, 0], [0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 1], [2, 1, 0], [0, 1, 0, 2], [0, 1, 2, 1], [0, 2, 1, 0], [1, 0, 2, 1], [1, 2, 1, 0], [0, 1, 0, 2, 1], [0, 1, 2, 1, 0], [1, 0, 2, 1, 0], [0, 1, 0, 2, 1, 0]]

def tbl : List (List ℕ) := [[1, 0, 4, 5, 2, 3, 9, 10, 11, 6, 7, 8, 15, 16, 17, 12, 13, 14, 20, 21, 18, 19, 23, 22], [2, 6, 0, 7, 9, 12, 1, 3, 13, 4, 15, 18, 5, 8, 19, 10, 20, 22, 11, 14, 16, 23, 17, 21], [3, 5, 8, 0, 11, 1, 14, 13, 2, 17, 16, 4, 19, 7, 6, 21, 10, 9, 22, 12, 23, 15, 18, 20]]

def T (i : Fin 3) (k : ℕ) : ℕ := (tbl.getD i.val []).getD k 0

theorem Tlt : ∀ i : Fin 3, ∀ k, k < 24 → T i k < 24 := by decide

theorem c0_0 : cs.wordProd (0 :: nfs.getD 0 []) = cs.wordProd (nfs.getD (T 0 0) []) := by
  show cs.wordProd [0] = cs.wordProd [0]
  rfl

theorem c0_1 : cs.wordProd (0 :: nfs.getD 1 []) = cs.wordProd (nfs.getD (T 0 1) []) := by
  show cs.wordProd [0, 0] = cs.wordProd []
  calc cs.wordProd [0, 0] = cs.wordProd [] := st [] [0, 0] [] [] Rd0

theorem c0_2 : cs.wordProd (0 :: nfs.getD 2 []) = cs.wordProd (nfs.getD (T 0 2) []) := by
  show cs.wordProd [0, 1] = cs.wordProd [0, 1]
  rfl

theorem c0_3 : cs.wordProd (0 :: nfs.getD 3 []) = cs.wordProd (nfs.getD (T 0 3) []) := by
  show cs.wordProd [0, 2] = cs.wordProd [0, 2]
  rfl

theorem c0_4 : cs.wordProd (0 :: nfs.getD 4 []) = cs.wordProd (nfs.getD (T 0 4) []) := by
  show cs.wordProd [0, 0, 1] = cs.wordProd [1]
  calc cs.wordProd [0, 0, 1] = cs.wordProd [1] := st [] [0, 0] [] [1] Rd0

theorem c0_5 : cs.wordProd (0 :: nfs.getD 5 []) = cs.wordProd (nfs.getD (T 0 5) []) := by
  show cs.wordProd [0, 0, 2] = cs.wordProd [2]
  calc cs.wordProd [0, 0, 2] = cs.wordProd [2] := st [] [0, 0] [] [2] Rd0

theorem c0_6 : cs.wordProd (0 :: nfs.getD 6 []) = cs.wordProd (nfs.getD (T 0 6) []) := by
  show cs.wordProd [0, 1, 0] = cs.wordProd [0, 1, 0]
  rfl

theorem c0_7 : cs.wordProd (0 :: nfs.getD 7 []) = cs.wordProd (nfs.getD (T 0 7) []) := by
  show cs.wordProd [0, 1, 2] = cs.wordProd [0, 1, 2]
  rfl

theorem c0_8 : cs.wordProd (0 :: nfs.getD 8 []) = cs.wordProd (nfs.getD (T 0 8) []) := by
  show cs.wordProd [0, 2, 1] = cs.wordProd [0, 2, 1]
  rfl

theorem c0_9 : cs.wordProd (0 :: nfs.getD 9 []) = cs.wordProd (nfs.getD (T 0 9) []) := by
  show cs.wordProd [0, 0, 1, 0] = cs.wordProd [1, 0]
  calc cs.wordProd [0, 0, 1, 0] = cs.wordProd [1, 0] := st [] [0, 0] [] [1, 0] Rd0

theorem c0_10 : cs.wordProd (0 :: nfs.getD 10 []) = cs.wordProd (nfs.getD (T 0 10) []) := by
  show cs.wordProd [0, 0, 1, 2] = cs.wordProd [1, 2]
  calc cs.wordProd [0, 0, 1, 2] = cs.wordProd [1, 2] := st [] [0, 0] [] [1, 2] Rd0

theorem c0_11 : cs.wordProd (0 :: nfs.getD 11 []) = cs.wordProd (nfs.getD (T 0 11) []) := by
  show cs.wordProd [0, 0, 2, 1] = cs.wordProd [2, 1]
  calc cs.wordProd [0, 0, 2, 1] = cs.wordProd [2, 1] := st [] [0, 0] [] [2, 1] Rd0

theorem c0_12 : cs.wordProd (0 :: nfs.getD 12 []) = cs.wordProd (nfs.getD (T 0 12) []) := by
  show cs.wordProd [0, 1, 0, 2] = cs.wordProd [0, 1, 0, 2]
  rfl

theorem c0_13 : cs.wordProd (0 :: nfs.getD 13 []) = cs.wordProd (nfs.getD (T 0 13) []) := by
  show cs.wordProd [0, 1, 2, 1] = cs.wordProd [0, 1, 2, 1]
  rfl

theorem c0_14 : cs.wordProd (0 :: nfs.getD 14 []) = cs.wordProd (nfs.getD (T 0 14) []) := by
  show cs.wordProd [0, 2, 1, 0] = cs.wordProd [0, 2, 1, 0]
  rfl

theorem c0_15 : cs.wordProd (0 :: nfs.getD 15 []) = cs.wordProd (nfs.getD (T 0 15) []) := by
  show cs.wordProd [0, 0, 1, 0, 2] = cs.wordProd [1, 0, 2]
  calc cs.wordProd [0, 0, 1, 0, 2] = cs.wordProd [1, 0, 2] := st [] [0, 0] [] [1, 0, 2] Rd0

theorem c0_16 : cs.wordProd (0 :: nfs.getD 16 []) = cs.wordProd (nfs.getD (T 0 16) []) := by
  show cs.wordProd [0, 0, 1, 2, 1] = cs.wordProd [1, 2, 1]
  calc cs.wordProd [0, 0, 1, 2, 1] = cs.wordProd [1, 2, 1] := st [] [0, 0] [] [1, 2, 1] Rd0

theorem c0_17 : cs.wordProd (0 :: nfs.getD 17 []) = cs.wordProd (nfs.getD (T 0 17) []) := by
  show cs.wordProd [0, 0, 2, 1, 0] = cs.wordProd [2, 1, 0]
  calc cs.wordProd [0, 0, 2, 1, 0] = cs.wordProd [2, 1, 0] := st [] [0, 0] [] [2, 1, 0] Rd0

theorem c0_18 : cs.wordProd (0 :: nfs.getD 18 []) = cs.wordProd (nfs.getD (T 0 18) []) := by
  show cs.wordProd [0, 1, 0, 2, 1] = cs.wordProd [0, 1, 0, 2, 1]
  rfl

theorem c0_19 : cs.wordProd (0 :: nfs.getD 19 []) = cs.wordProd (nfs.getD (T 0 19) []) := by
  show cs.wordProd [0, 1, 2, 1, 0] = cs.wordProd [0, 1, 2, 1, 0]
  rfl

theorem c0_20 : cs.wordProd (0 :: nfs.getD 20 []) = cs.wordProd (nfs.getD (T 0 20) []) := by
  show cs.wordProd [0, 0, 1, 0, 2, 1] = cs.wordProd [1, 0, 2, 1]
  calc cs.wordProd [0, 0, 1, 0, 2, 1] = cs.wordProd [1, 0, 2, 1] := st [] [0, 0] [] [1, 0, 2, 1] Rd0

theorem c0_21 : cs.wordProd (0 :: nfs.getD 21 []) = cs.wordProd (nfs.getD (T 0 21) []) := by
  show cs.wordProd [0, 0, 1, 2, 1, 0] = cs.wordProd [1, 2, 1, 0]
  calc cs.wordProd [0, 0, 1, 2, 1, 0] = cs.wordProd [1, 2, 1, 0] := st [] [0, 0] [] [1, 2, 1, 0] Rd0

theorem c0_22 : cs.wordProd (0 :: nfs.getD 22 []) = cs.wordProd (nfs.getD (T 0 22) []) := by
  show cs.wordProd [0, 1, 0, 2, 1, 0] = cs.wordProd [0, 1, 0, 2, 1, 0]
  rfl

theorem c0_23 : cs.wordProd (0 :: nfs.getD 23 []) = cs.wordProd (nfs.getD (T 0 23) []) := by
  show cs.wordProd [0, 0, 1, 0, 2, 1, 0] = cs.wordProd [1, 0, 2, 1, 0]
  calc cs.wordProd [0, 0, 1, 0, 2, 1, 0] = cs.wordProd [1, 0, 2, 1, 0] := st [] [0, 0] [] [1, 0, 2, 1, 0] Rd0

theorem c1_0 : cs.wordProd (1 :: nfs.getD 0 []) = cs.wordProd (nfs.getD (T 1 0) []) := by
  show cs.wordProd [1] = cs.wordProd [1]
  rfl

theorem c1_1 : cs.wordProd (1 :: nfs.getD 1 []) = cs.wordProd (nfs.getD (T 1 1) []) := by
  show cs.wordProd [1, 0] = cs.wordProd [1, 0]
  rfl

theorem c1_2 : cs.wordProd (1 :: nfs.getD 2 []) = cs.wordProd (nfs.getD (T 1 2) []) := by
  show cs.wordProd [1, 1] = cs.wordProd []
  calc cs.wordProd [1, 1] = cs.wordProd [] := st [] [1, 1] [] [] Rd1

theorem c1_3 : cs.wordProd (1 :: nfs.getD 3 []) = cs.wordProd (nfs.getD (T 1 3) []) := by
  show cs.wordProd [1, 2] = cs.wordProd [1, 2]
  rfl

theorem c1_4 : cs.wordProd (1 :: nfs.getD 4 []) = cs.wordProd (nfs.getD (T 1 4) []) := by
  show cs.wordProd [1, 0, 1] = cs.wordProd [0, 1, 0]
  calc cs.wordProd [1, 0, 1] = cs.wordProd [0, 1, 0] := st [] [1, 0, 1] [0, 1, 0] [] B01

theorem c1_5 : cs.wordProd (1 :: nfs.getD 5 []) = cs.wordProd (nfs.getD (T 1 5) []) := by
  show cs.wordProd [1, 0, 2] = cs.wordProd [1, 0, 2]
  rfl

theorem c1_6 : cs.wordProd (1 :: nfs.getD 6 []) = cs.wordProd (nfs.getD (T 1 6) []) := by
  show cs.wordProd [1, 1, 0] = cs.wordProd [0]
  calc cs.wordProd [1, 1, 0] = cs.wordProd [0] := st [] [1, 1] [] [0] Rd1

theorem c1_7 : cs.wordProd (1 :: nfs.getD 7 []) = cs.wordProd (nfs.getD (T 1 7) []) := by
  show cs.wordProd [1, 1, 2] = cs.wordProd [2]
  calc cs.wordProd [1, 1, 2] = cs.wordProd [2] := st [] [1, 1] [] [2] Rd1

theorem c1_8 : cs.wordProd (1 :: nfs.getD 8 []) = cs.wordProd (nfs.getD (T 1 8) []) := by
  show cs.wordProd [1, 2, 1] = cs.wordProd [1, 2, 1]
  rfl

theorem c1_9 : cs.wordProd (1 :: nfs.getD 9 []) = cs.wordProd (nfs.getD (T 1 9) []) := by
  show cs.wordProd [1, 0, 1, 0] = cs.wordProd [0, 1]
  calc cs.wordProd [1, 0, 1, 0] = cs.wordProd [0, 1, 0, 0] := st [] [1, 0, 1] [0, 1, 0] [0] B01
    _ = cs.wordProd [0, 1] := st [0, 1] [0, 0] [] [] Rd0

theorem c1_10 : cs.wordProd (1 :: nfs.getD 10 []) = cs.wordProd (nfs.getD (T 1 10) []) := by
  show cs.wordProd [1, 0, 1, 2] = cs.wordProd [0, 1, 0, 2]
  calc cs.wordProd [1, 0, 1, 2] = cs.wordProd [0, 1, 0, 2] := st [] [1, 0, 1] [0, 1, 0] [2] B01

theorem c1_11 : cs.wordProd (1 :: nfs.getD 11 []) = cs.wordProd (nfs.getD (T 1 11) []) := by
  show cs.wordProd [1, 0, 2, 1] = cs.wordProd [1, 0, 2, 1]
  rfl

theorem c1_12 : cs.wordProd (1 :: nfs.getD 12 []) = cs.wordProd (nfs.getD (T 1 12) []) := by
  show cs.wordProd [1, 1, 0, 2] = cs.wordProd [0, 2]
  calc cs.wordProd [1, 1, 0, 2] = cs.wordProd [0, 2] := st [] [1, 1] [] [0, 2] Rd1

theorem c1_13 : cs.wordProd (1 :: nfs.getD 13 []) = cs.wordProd (nfs.getD (T 1 13) []) := by
  show cs.wordProd [1, 1, 2, 1] = cs.wordProd [2, 1]
  calc cs.wordProd [1, 1, 2, 1] = cs.wordProd [2, 1] := st [] [1, 1] [] [2, 1] Rd1

theorem c1_14 : cs.wordProd (1 :: nfs.getD 14 []) = cs.wordProd (nfs.getD (T 1 14) []) := by
  show cs.wordProd [1, 2, 1, 0] = cs.wordProd [1, 2, 1, 0]
  rfl

theorem c1_15 : cs.wordProd (1 :: nfs.getD 15 []) = cs.wordProd (nfs.getD (T 1 15) []) := by
  show cs.wordProd [1, 0, 1, 0, 2] = cs.wordProd [0, 1, 2]
  calc cs.wordProd [1, 0, 1, 0, 2] = cs.wordProd [0, 1, 0, 0, 2] := st [] [1, 0, 1] [0, 1, 0] [0, 2] B01
    _ = cs.wordProd [0, 1, 2] := st [0, 1] [0, 0] [] [2] Rd0

theorem c1_16 : cs.wordProd (1 :: nfs.getD 16 []) = cs.wordProd (nfs.getD (T 1 16) []) := by
  show cs.wordProd [1, 0, 1, 2, 1] = cs.wordProd [0, 1, 0, 2, 1]
  calc cs.wordProd [1, 0, 1, 2, 1] = cs.wordProd [0, 1, 0, 2, 1] := st [] [1, 0, 1] [0, 1, 0] [2, 1] B01

theorem c1_17 : cs.wordProd (1 :: nfs.getD 17 []) = cs.wordProd (nfs.getD (T 1 17) []) := by
  show cs.wordProd [1, 0, 2, 1, 0] = cs.wordProd [1, 0, 2, 1, 0]
  rfl

theorem c1_18 : cs.wordProd (1 :: nfs.getD 18 []) = cs.wordProd (nfs.getD (T 1 18) []) := by
  show cs.wordProd [1, 1, 0, 2, 1] = cs.wordProd [0, 2, 1]
  calc cs.wordProd [1, 1, 0, 2, 1] = cs.wordProd [0, 2, 1] := st [] [1, 1] [] [0, 2, 1] Rd1

theorem c1_19 : cs.wordProd (1 :: nfs.getD 19 []) = cs.wordProd (nfs.getD (T 1 19) []) := by
  show cs.wordProd [1, 1, 2, 1, 0] = cs.wordProd [2, 1, 0]
  calc cs.wordProd [1, 1, 2, 1, 0] = cs.wordProd [2, 1, 0] := st [] [1, 1] [] [2, 1, 0] Rd1

theorem c1_20 : cs.wordProd (1 :: nfs.getD 20 []) = cs.wordProd (nfs.getD (T 1 20) []) := by
  show cs.wordProd [1, 0, 1, 0, 2, 1] = cs.wordProd [0, 1, 2, 1]
  calc cs.wordProd [1, 0, 1, 0, 2, 1] = cs.wordProd [0, 1, 0, 0, 2, 1] := st [] [1, 0, 1] [0, 1, 0] [0, 2, 1] B01
    _ = cs.wordProd [0, 1, 2, 1] := st [0, 1] [0, 0] [] [2, 1] Rd0

theorem c1_21 : cs.wordProd (1 :: nfs.getD 21 []) = cs.wordProd (nfs.getD (T 1 21) []) := by
  show cs.wordProd [1, 0, 1, 2, 1, 0] = cs.wordProd [0, 1, 0, 2, 1, 0]
  calc cs.wordProd [1, 0, 1, 2, 1, 0] = cs.wordProd [0, 1, 0, 2, 1, 0] := st [] [1, 0, 1] [0, 1, 0] [2, 1, 0] B01

theorem c1_22 : cs.wordProd (1 :: nfs.getD 22 []) = cs.wordProd (nfs.getD (T 1 22) []) := by
  show cs.wordProd [1, 1, 0, 2, 1, 0] = cs.wordProd [0, 2, 1, 0]
  calc cs.wordProd [1, 1, 0, 2, 1, 0] = cs.wordProd [0, 2, 1, 0] := st [] [1, 1] [] [0, 2, 1, 0] Rd1

theorem c1_23 : cs.wordProd (1 :: nfs.getD 23 []) = cs.wordProd (nfs.getD (T 1 23) []) := by
  show cs.wordProd [1, 0, 1, 0, 2, 1, 0] = cs.wordProd [0, 1, 2, 1, 0]
  calc cs.wordProd [1, 0, 1, 0, 2, 1, 0] = cs.wordProd [0, 1, 0, 0, 2, 1, 0] := st [] [1, 0, 1] [0, 1, 0] [0, 2, 1, 0] B01
    _ = cs.wordProd [0, 1, 2, 1, 0] := st [0, 1] [0, 0] [] [2, 1, 0] Rd0

theorem c2_0 : cs.wordProd (2 :: nfs.getD 0 []) = cs.wordProd (nfs.getD (T 2 0) []) := by
  show cs.wordProd [2] = cs.wordProd [2]
  rfl

theorem c2_1 : cs.wordProd (2 :: nfs.getD 1 []) = cs.wordProd (nfs.getD (T 2 1) []) := by
  show cs.wordProd [2, 0] = cs.wordProd [0, 2]
  calc cs.wordProd [2, 0] = cs.wordProd [0, 2] := st [] [2, 0] [0, 2] [] (B02).symm

theorem c2_2 : cs.wordProd (2 :: nfs.getD 2 []) = cs.wordProd (nfs.getD (T 2 2) []) := by
  show cs.wordProd [2, 1] = cs.wordProd [2, 1]
  rfl

theorem c2_3 : cs.wordProd (2 :: nfs.getD 3 []) = cs.wordProd (nfs.getD (T 2 3) []) := by
  show cs.wordProd [2, 2] = cs.wordProd []
  calc cs.wordProd [2, 2] = cs.wordProd [] := st [] [2, 2] [] [] Rd2

theorem c2_4 : cs.wordProd (2 :: nfs.getD 4 []) = cs.wordProd (nfs.getD (T 2 4) []) := by
  show cs.wordProd [2, 0, 1] = cs.wordProd [0, 2, 1]
  calc cs.wordProd [2, 0, 1] = cs.wordProd [0, 2, 1] := st [] [2, 0] [0, 2] [1] (B02).symm

theorem c2_5 : cs.wordProd (2 :: nfs.getD 5 []) = cs.wordProd (nfs.getD (T 2 5) []) := by
  show cs.wordProd [2, 0, 2] = cs.wordProd [0]
  calc cs.wordProd [2, 0, 2] = cs.wordProd [2, 2, 0] := st [2] [0, 2] [2, 0] [] B02
    _ = cs.wordProd [0] := st [] [2, 2] [] [0] Rd2

theorem c2_6 : cs.wordProd (2 :: nfs.getD 6 []) = cs.wordProd (nfs.getD (T 2 6) []) := by
  show cs.wordProd [2, 1, 0] = cs.wordProd [2, 1, 0]
  rfl

theorem c2_7 : cs.wordProd (2 :: nfs.getD 7 []) = cs.wordProd (nfs.getD (T 2 7) []) := by
  show cs.wordProd [2, 1, 2] = cs.wordProd [1, 2, 1]
  calc cs.wordProd [2, 1, 2] = cs.wordProd [1, 2, 1] := st [] [2, 1, 2] [1, 2, 1] [] B12

theorem c2_8 : cs.wordProd (2 :: nfs.getD 8 []) = cs.wordProd (nfs.getD (T 2 8) []) := by
  show cs.wordProd [2, 2, 1] = cs.wordProd [1]
  calc cs.wordProd [2, 2, 1] = cs.wordProd [1] := st [] [2, 2] [] [1] Rd2

theorem c2_9 : cs.wordProd (2 :: nfs.getD 9 []) = cs.wordProd (nfs.getD (T 2 9) []) := by
  show cs.wordProd [2, 0, 1, 0] = cs.wordProd [0, 2, 1, 0]
  calc cs.wordProd [2, 0, 1, 0] = cs.wordProd [0, 2, 1, 0] := st [] [2, 0] [0, 2] [1, 0] (B02).symm

theorem c2_10 : cs.wordProd (2 :: nfs.getD 10 []) = cs.wordProd (nfs.getD (T 2 10) []) := by
  show cs.wordProd [2, 0, 1, 2] = cs.wordProd [0, 1, 2, 1]
  calc cs.wordProd [2, 0, 1, 2] = cs.wordProd [0, 2, 1, 2] := st [] [2, 0] [0, 2] [1, 2] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1] := st [0] [2, 1, 2] [1, 2, 1] [] B12

theorem c2_11 : cs.wordProd (2 :: nfs.getD 11 []) = cs.wordProd (nfs.getD (T 2 11) []) := by
  show cs.wordProd [2, 0, 2, 1] = cs.wordProd [0, 1]
  calc cs.wordProd [2, 0, 2, 1] = cs.wordProd [2, 2, 0, 1] := st [2] [0, 2] [2, 0] [1] B02
    _ = cs.wordProd [0, 1] := st [] [2, 2] [] [0, 1] Rd2

theorem c2_12 : cs.wordProd (2 :: nfs.getD 12 []) = cs.wordProd (nfs.getD (T 2 12) []) := by
  show cs.wordProd [2, 1, 0, 2] = cs.wordProd [1, 2, 1, 0]
  calc cs.wordProd [2, 1, 0, 2] = cs.wordProd [2, 1, 2, 0] := st [2, 1] [0, 2] [2, 0] [] B02
    _ = cs.wordProd [1, 2, 1, 0] := st [] [2, 1, 2] [1, 2, 1] [0] B12

theorem c2_13 : cs.wordProd (2 :: nfs.getD 13 []) = cs.wordProd (nfs.getD (T 2 13) []) := by
  show cs.wordProd [2, 1, 2, 1] = cs.wordProd [1, 2]
  calc cs.wordProd [2, 1, 2, 1] = cs.wordProd [1, 2, 1, 1] := st [] [2, 1, 2] [1, 2, 1] [1] B12
    _ = cs.wordProd [1, 2] := st [1, 2] [1, 1] [] [] Rd1

theorem c2_14 : cs.wordProd (2 :: nfs.getD 14 []) = cs.wordProd (nfs.getD (T 2 14) []) := by
  show cs.wordProd [2, 2, 1, 0] = cs.wordProd [1, 0]
  calc cs.wordProd [2, 2, 1, 0] = cs.wordProd [1, 0] := st [] [2, 2] [] [1, 0] Rd2

theorem c2_15 : cs.wordProd (2 :: nfs.getD 15 []) = cs.wordProd (nfs.getD (T 2 15) []) := by
  show cs.wordProd [2, 0, 1, 0, 2] = cs.wordProd [0, 1, 2, 1, 0]
  calc cs.wordProd [2, 0, 1, 0, 2] = cs.wordProd [2, 0, 1, 2, 0] := st [2, 0, 1] [0, 2] [2, 0] [] B02
    _ = cs.wordProd [0, 2, 1, 2, 0] := st [] [2, 0] [0, 2] [1, 2, 0] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 0] := st [0] [2, 1, 2] [1, 2, 1] [0] B12

theorem c2_16 : cs.wordProd (2 :: nfs.getD 16 []) = cs.wordProd (nfs.getD (T 2 16) []) := by
  show cs.wordProd [2, 0, 1, 2, 1] = cs.wordProd [0, 1, 2]
  calc cs.wordProd [2, 0, 1, 2, 1] = cs.wordProd [0, 2, 1, 2, 1] := st [] [2, 0] [0, 2] [1, 2, 1] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 1] := st [0] [2, 1, 2] [1, 2, 1] [1] B12
    _ = cs.wordProd [0, 1, 2] := st [0, 1, 2] [1, 1] [] [] Rd1

theorem c2_17 : cs.wordProd (2 :: nfs.getD 17 []) = cs.wordProd (nfs.getD (T 2 17) []) := by
  show cs.wordProd [2, 0, 2, 1, 0] = cs.wordProd [0, 1, 0]
  calc cs.wordProd [2, 0, 2, 1, 0] = cs.wordProd [2, 2, 0, 1, 0] := st [2] [0, 2] [2, 0] [1, 0] B02
    _ = cs.wordProd [0, 1, 0] := st [] [2, 2] [] [0, 1, 0] Rd2

theorem c2_18 : cs.wordProd (2 :: nfs.getD 18 []) = cs.wordProd (nfs.getD (T 2 18) []) := by
  show cs.wordProd [2, 1, 0, 2, 1] = cs.wordProd [1, 0, 2, 1, 0]
  calc cs.wordProd [2, 1, 0, 2, 1] = cs.wordProd [2, 1, 2, 0, 1] := st [2, 1] [0, 2] [2, 0] [1] B02
    _ = cs.wordProd [1, 2, 1, 0, 1] := st [] [2, 1, 2] [1, 2, 1] [0, 1] B12
    _ = cs.wordProd [1, 2, 0, 1, 0] := st [1, 2] [1, 0, 1] [0, 1, 0] [] B01
    _ = cs.wordProd [1, 0, 2, 1, 0] := st [1] [2, 0] [0, 2] [1, 0] (B02).symm

theorem c2_19 : cs.wordProd (2 :: nfs.getD 19 []) = cs.wordProd (nfs.getD (T 2 19) []) := by
  show cs.wordProd [2, 1, 2, 1, 0] = cs.wordProd [1, 0, 2]
  calc cs.wordProd [2, 1, 2, 1, 0] = cs.wordProd [1, 2, 1, 1, 0] := st [] [2, 1, 2] [1, 2, 1] [1, 0] B12
    _ = cs.wordProd [1, 2, 0] := st [1, 2] [1, 1] [] [0] Rd1
    _ = cs.wordProd [1, 0, 2] := st [1] [2, 0] [0, 2] [] (B02).symm

theorem c2_20 : cs.wordProd (2 :: nfs.getD 20 []) = cs.wordProd (nfs.getD (T 2 20) []) := by
  show cs.wordProd [2, 0, 1, 0, 2, 1] = cs.wordProd [0, 1, 0, 2, 1, 0]
  calc cs.wordProd [2, 0, 1, 0, 2, 1] = cs.wordProd [2, 0, 1, 2, 0, 1] := st [2, 0, 1] [0, 2] [2, 0] [1] B02
    _ = cs.wordProd [0, 2, 1, 2, 0, 1] := st [] [2, 0] [0, 2] [1, 2, 0, 1] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 0, 1] := st [0] [2, 1, 2] [1, 2, 1] [0, 1] B12
    _ = cs.wordProd [0, 1, 2, 0, 1, 0] := st [0, 1, 2] [1, 0, 1] [0, 1, 0] [] B01
    _ = cs.wordProd [0, 1, 0, 2, 1, 0] := st [0, 1] [2, 0] [0, 2] [1, 0] (B02).symm

theorem c2_21 : cs.wordProd (2 :: nfs.getD 21 []) = cs.wordProd (nfs.getD (T 2 21) []) := by
  show cs.wordProd [2, 0, 1, 2, 1, 0] = cs.wordProd [0, 1, 0, 2]
  calc cs.wordProd [2, 0, 1, 2, 1, 0] = cs.wordProd [0, 2, 1, 2, 1, 0] := st [] [2, 0] [0, 2] [1, 2, 1, 0] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 1, 0] := st [0] [2, 1, 2] [1, 2, 1] [1, 0] B12
    _ = cs.wordProd [0, 1, 2, 0] := st [0, 1, 2] [1, 1] [] [0] Rd1
    _ = cs.wordProd [0, 1, 0, 2] := st [0, 1] [2, 0] [0, 2] [] (B02).symm

theorem c2_22 : cs.wordProd (2 :: nfs.getD 22 []) = cs.wordProd (nfs.getD (T 2 22) []) := by
  show cs.wordProd [2, 1, 0, 2, 1, 0] = cs.wordProd [1, 0, 2, 1]
  calc cs.wordProd [2, 1, 0, 2, 1, 0] = cs.wordProd [2, 1, 2, 0, 1, 0] := st [2, 1] [0, 2] [2, 0] [1, 0] B02
    _ = cs.wordProd [2, 1, 2, 1, 0, 1] := st [2, 1, 2] [0, 1, 0] [1, 0, 1] [] (B01).symm
    _ = cs.wordProd [1, 2, 1, 1, 0, 1] := st [] [2, 1, 2] [1, 2, 1] [1, 0, 1] B12
    _ = cs.wordProd [1, 2, 0, 1] := st [1, 2] [1, 1] [] [0, 1] Rd1
    _ = cs.wordProd [1, 0, 2, 1] := st [1] [2, 0] [0, 2] [1] (B02).symm

theorem c2_23 : cs.wordProd (2 :: nfs.getD 23 []) = cs.wordProd (nfs.getD (T 2 23) []) := by
  show cs.wordProd [2, 0, 1, 0, 2, 1, 0] = cs.wordProd [0, 1, 0, 2, 1]
  calc cs.wordProd [2, 0, 1, 0, 2, 1, 0] = cs.wordProd [2, 0, 1, 2, 0, 1, 0] := st [2, 0, 1] [0, 2] [2, 0] [1, 0] B02
    _ = cs.wordProd [2, 0, 1, 2, 1, 0, 1] := st [2, 0, 1, 2] [0, 1, 0] [1, 0, 1] [] (B01).symm
    _ = cs.wordProd [0, 2, 1, 2, 1, 0, 1] := st [] [2, 0] [0, 2] [1, 2, 1, 0, 1] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 1, 0, 1] := st [0] [2, 1, 2] [1, 2, 1] [1, 0, 1] B12
    _ = cs.wordProd [0, 1, 2, 0, 1] := st [0, 1, 2] [1, 1] [] [0, 1] Rd1
    _ = cs.wordProd [0, 1, 0, 2, 1] := st [0, 1] [2, 0] [0, 2] [1] (B02).symm

theorem cl (i : Fin 3) (k : ℕ) (hk : k < 24) :
    cs.wordProd (i :: nfs.getD k []) = cs.wordProd (nfs.getD (T i k) []) := by
  fin_cases i <;> interval_cases k
  exacts [c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7, c0_8, c0_9, c0_10, c0_11, c0_12, c0_13, c0_14, c0_15, c0_16, c0_17, c0_18, c0_19, c0_20, c0_21, c0_22, c0_23, c1_0, c1_1, c1_2, c1_3, c1_4, c1_5, c1_6, c1_7, c1_8, c1_9, c1_10, c1_11, c1_12, c1_13, c1_14, c1_15, c1_16, c1_17, c1_18, c1_19, c1_20, c1_21, c1_22, c1_23, c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7, c2_8, c2_9, c2_10, c2_11, c2_12, c2_13, c2_14, c2_15, c2_16, c2_17, c2_18, c2_19, c2_20, c2_21, c2_22, c2_23]

theorem all_nf (w : MX.Group) : ∃ k < 24, w = cs.wordProd (nfs.getD k []) := by
  obtain ⟨l, rfl⟩ := cs.wordProd_surjective w
  induction l with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons i l ih =>
    obtain ⟨k, hk, h⟩ := ih
    exact ⟨T i k, Tlt i k hk, by rw [cs.wordProd_cons, h, ← cs.wordProd_cons, cl i k hk]⟩
theorem distinct : ∀ k < 24, ∀ k' < 24,
    ((nfs.getD k []).map gen).prod = ((nfs.getD k' []).map gen).prod → k = k' := by decide +kernel
theorem φ_inj : Function.Injective φ := by
  intro a b h
  obtain ⟨k, hk, rfl⟩ := all_nf a
  obtain ⟨k', hk', rfl⟩ := all_nf b
  rw [φ_word, φ_word] at h
  rw [distinct k hk k' hk' h]
theorem card_group : Nat.card MX.Group = 24 := by
  have hb : Function.Bijective (fun k : Fin 24 => cs.wordProd (nfs.getD k.val [])) := by
    refine ⟨fun a b h => ?_, fun w => ?_⟩
    · have h2 := congrArg φ h
      simp only [φ_word] at h2
      exact Fin.ext (distinct a.val a.isLt b.val b.isLt h2)
    · obtain ⟨k, hk, rfl⟩ := all_nf w
      exact ⟨⟨k, hk⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective _ hb, Nat.card_eq_fintype_card, Fintype.card_fin]
theorem MX_eq : MX = CoxeterMatrix.A 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem φ_surj : Function.Surjective φ := by
  have h : ∀ σ : Perm (Fin 4), ∃ k < 24, ((nfs.getD k []).map gen).prod = σ := by decide +kernel
  intro σ
  obtain ⟨k, -, hk⟩ := h σ
  exact ⟨cs.wordProd (nfs.getD k []), by rw [φ_word, hk]⟩
/-- `S₄` with the adjacent transpositions `s₁, s₂, s₃` is a Coxeter system of type `A₃`. -/
noncomputable def coxA3 : CoxeterSystem MX (Perm (Fin 4)) :=
  ⟨(MulEquiv.ofBijective φ ⟨φ_inj, φ_surj⟩).symm⟩
theorem coxA3_simple (i : Fin 3) : coxA3.simple i = gen i := by
  show (MulEquiv.ofBijective φ ⟨φ_inj, φ_surj⟩).symm.symm (MX.simple i) = gen i
  rw [MulEquiv.symm_symm]
  exact cs.lift_apply_simple liftable i
end A3Cox

namespace B3Cox
open Equiv

def MX : CoxeterMatrix (Fin 3) where
  M := !![1, 4, 2; 4, 1, 3; 2, 3, 1]
  off_diagonal := by intro i i'; fin_cases i <;> fin_cases i' <;> simp

abbrev cs : CoxeterSystem MX MX.Group := MX.toCoxeterSystem

def gen : Fin 3 → Perm (Fin 6) := ![B3.t0, B3.t1, B3.t2]

theorem liftable : MX.IsLiftable gen := by unfold CoxeterMatrix.IsLiftable; decide
noncomputable def φ : MX.Group →* Perm (Fin 6) := cs.lift ⟨gen, liftable⟩
theorem φ_word (l : List (Fin 3)) : φ (cs.wordProd l) = (l.map gen).prod := by
  induction l with
  | nil => simp [CoxeterSystem.wordProd]
  | cons i l ih => rw [cs.wordProd_cons, map_mul, ih, φ, cs.lift_apply_simple]; rfl
theorem st (x r r' y : List (Fin 3)) (h : cs.wordProd r = cs.wordProd r') :
    cs.wordProd (x ++ r ++ y) = cs.wordProd (x ++ r' ++ y) := by
  simp only [cs.wordProd_append, h]
theorem Rd (i : Fin 3) : cs.wordProd [i, i] = cs.wordProd [] := by
  simp only [CoxeterSystem.wordProd, List.map, List.prod_cons, List.prod_nil, mul_one]
  exact cs.simple_mul_simple_self i
theorem Rd0 : cs.wordProd [0, 0] = cs.wordProd [] := Rd 0
theorem Rd1 : cs.wordProd [1, 1] = cs.wordProd [] := Rd 1
theorem Rd2 : cs.wordProd [2, 2] = cs.wordProd [] := Rd 2

theorem B01 : cs.wordProd [0, 1, 0, 1] = cs.wordProd [1, 0, 1, 0] := by
  have h := cs.wordProd_braidWord_eq 0 1
  rwa [show CoxeterSystem.braidWord MX 0 1 = [0, 1, 0, 1] by decide,
    show CoxeterSystem.braidWord MX 1 0 = [1, 0, 1, 0] by decide] at h

theorem B02 : cs.wordProd [0, 2] = cs.wordProd [2, 0] := by
  have h := cs.wordProd_braidWord_eq 0 2
  rwa [show CoxeterSystem.braidWord MX 0 2 = [0, 2] by decide,
    show CoxeterSystem.braidWord MX 2 0 = [2, 0] by decide] at h

theorem B12 : cs.wordProd [2, 1, 2] = cs.wordProd [1, 2, 1] := by
  have h := cs.wordProd_braidWord_eq 1 2
  rwa [show CoxeterSystem.braidWord MX 1 2 = [2, 1, 2] by decide,
    show CoxeterSystem.braidWord MX 2 1 = [1, 2, 1] by decide] at h

def nfs : List (List (Fin 3)) := [[], [0], [1], [2], [0, 1], [0, 2], [1, 0], [1, 2], [2, 1], [0, 1, 0], [0, 1, 2], [0, 2, 1], [1, 0, 1], [1, 0, 2], [1, 2, 1], [2, 1, 0], [0, 1, 0, 1], [0, 1, 0, 2], [0, 1, 2, 1], [0, 2, 1, 0], [1, 0, 1, 2], [1, 0, 2, 1], [1, 2, 1, 0], [2, 1, 0, 1], [0, 1, 0, 1, 2], [0, 1, 0, 2, 1], [0, 1, 2, 1, 0], [0, 2, 1, 0, 1], [1, 0, 1, 2, 1], [1, 0, 2, 1, 0], [1, 2, 1, 0, 1], [2, 1, 0, 1, 2], [0, 1, 0, 1, 2, 1], [0, 1, 0, 2, 1, 0], [0, 1, 2, 1, 0, 1], [0, 2, 1, 0, 1, 2], [1, 0, 1, 2, 1, 0], [1, 0, 2, 1, 0, 1], [1, 2, 1, 0, 1, 2], [0, 1, 0, 1, 2, 1, 0], [0, 1, 0, 2, 1, 0, 1], [0, 1, 2, 1, 0, 1, 2], [1, 0, 1, 2, 1, 0, 1], [1, 0, 2, 1, 0, 1, 2], [0, 1, 0, 1, 2, 1, 0, 1], [0, 1, 0, 2, 1, 0, 1, 2], [1, 0, 1, 2, 1, 0, 1, 2], [0, 1, 0, 1, 2, 1, 0, 1, 2]]

def tbl : List (List ℕ) := [[1, 0, 4, 5, 2, 3, 9, 10, 11, 6, 7, 8, 16, 17, 18, 19, 12, 13, 14, 15, 24, 25, 26, 27, 20, 21, 22, 23, 32, 33, 34, 35, 28, 29, 30, 31, 39, 40, 41, 36, 37, 38, 44, 45, 42, 43, 47, 46], [2, 6, 0, 7, 12, 13, 1, 3, 14, 16, 20, 21, 4, 5, 8, 22, 9, 24, 28, 29, 10, 11, 15, 30, 17, 32, 36, 37, 18, 19, 23, 38, 25, 39, 42, 43, 26, 27, 31, 33, 44, 46, 34, 35, 40, 47, 41, 45], [3, 5, 8, 0, 11, 1, 15, 14, 2, 19, 18, 4, 23, 22, 7, 6, 27, 26, 10, 9, 31, 30, 13, 12, 35, 34, 17, 16, 38, 37, 21, 20, 41, 40, 25, 24, 43, 29, 28, 45, 33, 32, 46, 36, 47, 39, 42, 44]]

def T (i : Fin 3) (k : ℕ) : ℕ := (tbl.getD i.val []).getD k 0

theorem Tlt : ∀ i : Fin 3, ∀ k, k < 48 → T i k < 48 := by decide

theorem c0_0 : cs.wordProd (0 :: nfs.getD 0 []) = cs.wordProd (nfs.getD (T 0 0) []) := by
  show cs.wordProd [0] = cs.wordProd [0]
  rfl

theorem c0_1 : cs.wordProd (0 :: nfs.getD 1 []) = cs.wordProd (nfs.getD (T 0 1) []) := by
  show cs.wordProd [0, 0] = cs.wordProd []
  calc cs.wordProd [0, 0] = cs.wordProd [] := st [] [0, 0] [] [] Rd0

theorem c0_2 : cs.wordProd (0 :: nfs.getD 2 []) = cs.wordProd (nfs.getD (T 0 2) []) := by
  show cs.wordProd [0, 1] = cs.wordProd [0, 1]
  rfl

theorem c0_3 : cs.wordProd (0 :: nfs.getD 3 []) = cs.wordProd (nfs.getD (T 0 3) []) := by
  show cs.wordProd [0, 2] = cs.wordProd [0, 2]
  rfl

theorem c0_4 : cs.wordProd (0 :: nfs.getD 4 []) = cs.wordProd (nfs.getD (T 0 4) []) := by
  show cs.wordProd [0, 0, 1] = cs.wordProd [1]
  calc cs.wordProd [0, 0, 1] = cs.wordProd [1] := st [] [0, 0] [] [1] Rd0

theorem c0_5 : cs.wordProd (0 :: nfs.getD 5 []) = cs.wordProd (nfs.getD (T 0 5) []) := by
  show cs.wordProd [0, 0, 2] = cs.wordProd [2]
  calc cs.wordProd [0, 0, 2] = cs.wordProd [2] := st [] [0, 0] [] [2] Rd0

theorem c0_6 : cs.wordProd (0 :: nfs.getD 6 []) = cs.wordProd (nfs.getD (T 0 6) []) := by
  show cs.wordProd [0, 1, 0] = cs.wordProd [0, 1, 0]
  rfl

theorem c0_7 : cs.wordProd (0 :: nfs.getD 7 []) = cs.wordProd (nfs.getD (T 0 7) []) := by
  show cs.wordProd [0, 1, 2] = cs.wordProd [0, 1, 2]
  rfl

theorem c0_8 : cs.wordProd (0 :: nfs.getD 8 []) = cs.wordProd (nfs.getD (T 0 8) []) := by
  show cs.wordProd [0, 2, 1] = cs.wordProd [0, 2, 1]
  rfl

theorem c0_9 : cs.wordProd (0 :: nfs.getD 9 []) = cs.wordProd (nfs.getD (T 0 9) []) := by
  show cs.wordProd [0, 0, 1, 0] = cs.wordProd [1, 0]
  calc cs.wordProd [0, 0, 1, 0] = cs.wordProd [1, 0] := st [] [0, 0] [] [1, 0] Rd0

theorem c0_10 : cs.wordProd (0 :: nfs.getD 10 []) = cs.wordProd (nfs.getD (T 0 10) []) := by
  show cs.wordProd [0, 0, 1, 2] = cs.wordProd [1, 2]
  calc cs.wordProd [0, 0, 1, 2] = cs.wordProd [1, 2] := st [] [0, 0] [] [1, 2] Rd0

theorem c0_11 : cs.wordProd (0 :: nfs.getD 11 []) = cs.wordProd (nfs.getD (T 0 11) []) := by
  show cs.wordProd [0, 0, 2, 1] = cs.wordProd [2, 1]
  calc cs.wordProd [0, 0, 2, 1] = cs.wordProd [2, 1] := st [] [0, 0] [] [2, 1] Rd0

theorem c0_12 : cs.wordProd (0 :: nfs.getD 12 []) = cs.wordProd (nfs.getD (T 0 12) []) := by
  show cs.wordProd [0, 1, 0, 1] = cs.wordProd [0, 1, 0, 1]
  rfl

theorem c0_13 : cs.wordProd (0 :: nfs.getD 13 []) = cs.wordProd (nfs.getD (T 0 13) []) := by
  show cs.wordProd [0, 1, 0, 2] = cs.wordProd [0, 1, 0, 2]
  rfl

theorem c0_14 : cs.wordProd (0 :: nfs.getD 14 []) = cs.wordProd (nfs.getD (T 0 14) []) := by
  show cs.wordProd [0, 1, 2, 1] = cs.wordProd [0, 1, 2, 1]
  rfl

theorem c0_15 : cs.wordProd (0 :: nfs.getD 15 []) = cs.wordProd (nfs.getD (T 0 15) []) := by
  show cs.wordProd [0, 2, 1, 0] = cs.wordProd [0, 2, 1, 0]
  rfl

theorem c0_16 : cs.wordProd (0 :: nfs.getD 16 []) = cs.wordProd (nfs.getD (T 0 16) []) := by
  show cs.wordProd [0, 0, 1, 0, 1] = cs.wordProd [1, 0, 1]
  calc cs.wordProd [0, 0, 1, 0, 1] = cs.wordProd [1, 0, 1] := st [] [0, 0] [] [1, 0, 1] Rd0

theorem c0_17 : cs.wordProd (0 :: nfs.getD 17 []) = cs.wordProd (nfs.getD (T 0 17) []) := by
  show cs.wordProd [0, 0, 1, 0, 2] = cs.wordProd [1, 0, 2]
  calc cs.wordProd [0, 0, 1, 0, 2] = cs.wordProd [1, 0, 2] := st [] [0, 0] [] [1, 0, 2] Rd0

theorem c0_18 : cs.wordProd (0 :: nfs.getD 18 []) = cs.wordProd (nfs.getD (T 0 18) []) := by
  show cs.wordProd [0, 0, 1, 2, 1] = cs.wordProd [1, 2, 1]
  calc cs.wordProd [0, 0, 1, 2, 1] = cs.wordProd [1, 2, 1] := st [] [0, 0] [] [1, 2, 1] Rd0

theorem c0_19 : cs.wordProd (0 :: nfs.getD 19 []) = cs.wordProd (nfs.getD (T 0 19) []) := by
  show cs.wordProd [0, 0, 2, 1, 0] = cs.wordProd [2, 1, 0]
  calc cs.wordProd [0, 0, 2, 1, 0] = cs.wordProd [2, 1, 0] := st [] [0, 0] [] [2, 1, 0] Rd0

theorem c0_20 : cs.wordProd (0 :: nfs.getD 20 []) = cs.wordProd (nfs.getD (T 0 20) []) := by
  show cs.wordProd [0, 1, 0, 1, 2] = cs.wordProd [0, 1, 0, 1, 2]
  rfl

theorem c0_21 : cs.wordProd (0 :: nfs.getD 21 []) = cs.wordProd (nfs.getD (T 0 21) []) := by
  show cs.wordProd [0, 1, 0, 2, 1] = cs.wordProd [0, 1, 0, 2, 1]
  rfl

theorem c0_22 : cs.wordProd (0 :: nfs.getD 22 []) = cs.wordProd (nfs.getD (T 0 22) []) := by
  show cs.wordProd [0, 1, 2, 1, 0] = cs.wordProd [0, 1, 2, 1, 0]
  rfl

theorem c0_23 : cs.wordProd (0 :: nfs.getD 23 []) = cs.wordProd (nfs.getD (T 0 23) []) := by
  show cs.wordProd [0, 2, 1, 0, 1] = cs.wordProd [0, 2, 1, 0, 1]
  rfl

theorem c0_24 : cs.wordProd (0 :: nfs.getD 24 []) = cs.wordProd (nfs.getD (T 0 24) []) := by
  show cs.wordProd [0, 0, 1, 0, 1, 2] = cs.wordProd [1, 0, 1, 2]
  calc cs.wordProd [0, 0, 1, 0, 1, 2] = cs.wordProd [1, 0, 1, 2] := st [] [0, 0] [] [1, 0, 1, 2] Rd0

theorem c0_25 : cs.wordProd (0 :: nfs.getD 25 []) = cs.wordProd (nfs.getD (T 0 25) []) := by
  show cs.wordProd [0, 0, 1, 0, 2, 1] = cs.wordProd [1, 0, 2, 1]
  calc cs.wordProd [0, 0, 1, 0, 2, 1] = cs.wordProd [1, 0, 2, 1] := st [] [0, 0] [] [1, 0, 2, 1] Rd0

theorem c0_26 : cs.wordProd (0 :: nfs.getD 26 []) = cs.wordProd (nfs.getD (T 0 26) []) := by
  show cs.wordProd [0, 0, 1, 2, 1, 0] = cs.wordProd [1, 2, 1, 0]
  calc cs.wordProd [0, 0, 1, 2, 1, 0] = cs.wordProd [1, 2, 1, 0] := st [] [0, 0] [] [1, 2, 1, 0] Rd0

theorem c0_27 : cs.wordProd (0 :: nfs.getD 27 []) = cs.wordProd (nfs.getD (T 0 27) []) := by
  show cs.wordProd [0, 0, 2, 1, 0, 1] = cs.wordProd [2, 1, 0, 1]
  calc cs.wordProd [0, 0, 2, 1, 0, 1] = cs.wordProd [2, 1, 0, 1] := st [] [0, 0] [] [2, 1, 0, 1] Rd0

theorem c0_28 : cs.wordProd (0 :: nfs.getD 28 []) = cs.wordProd (nfs.getD (T 0 28) []) := by
  show cs.wordProd [0, 1, 0, 1, 2, 1] = cs.wordProd [0, 1, 0, 1, 2, 1]
  rfl

theorem c0_29 : cs.wordProd (0 :: nfs.getD 29 []) = cs.wordProd (nfs.getD (T 0 29) []) := by
  show cs.wordProd [0, 1, 0, 2, 1, 0] = cs.wordProd [0, 1, 0, 2, 1, 0]
  rfl

theorem c0_30 : cs.wordProd (0 :: nfs.getD 30 []) = cs.wordProd (nfs.getD (T 0 30) []) := by
  show cs.wordProd [0, 1, 2, 1, 0, 1] = cs.wordProd [0, 1, 2, 1, 0, 1]
  rfl

theorem c0_31 : cs.wordProd (0 :: nfs.getD 31 []) = cs.wordProd (nfs.getD (T 0 31) []) := by
  show cs.wordProd [0, 2, 1, 0, 1, 2] = cs.wordProd [0, 2, 1, 0, 1, 2]
  rfl

theorem c0_32 : cs.wordProd (0 :: nfs.getD 32 []) = cs.wordProd (nfs.getD (T 0 32) []) := by
  show cs.wordProd [0, 0, 1, 0, 1, 2, 1] = cs.wordProd [1, 0, 1, 2, 1]
  calc cs.wordProd [0, 0, 1, 0, 1, 2, 1] = cs.wordProd [1, 0, 1, 2, 1] := st [] [0, 0] [] [1, 0, 1, 2, 1] Rd0

theorem c0_33 : cs.wordProd (0 :: nfs.getD 33 []) = cs.wordProd (nfs.getD (T 0 33) []) := by
  show cs.wordProd [0, 0, 1, 0, 2, 1, 0] = cs.wordProd [1, 0, 2, 1, 0]
  calc cs.wordProd [0, 0, 1, 0, 2, 1, 0] = cs.wordProd [1, 0, 2, 1, 0] := st [] [0, 0] [] [1, 0, 2, 1, 0] Rd0

theorem c0_34 : cs.wordProd (0 :: nfs.getD 34 []) = cs.wordProd (nfs.getD (T 0 34) []) := by
  show cs.wordProd [0, 0, 1, 2, 1, 0, 1] = cs.wordProd [1, 2, 1, 0, 1]
  calc cs.wordProd [0, 0, 1, 2, 1, 0, 1] = cs.wordProd [1, 2, 1, 0, 1] := st [] [0, 0] [] [1, 2, 1, 0, 1] Rd0

theorem c0_35 : cs.wordProd (0 :: nfs.getD 35 []) = cs.wordProd (nfs.getD (T 0 35) []) := by
  show cs.wordProd [0, 0, 2, 1, 0, 1, 2] = cs.wordProd [2, 1, 0, 1, 2]
  calc cs.wordProd [0, 0, 2, 1, 0, 1, 2] = cs.wordProd [2, 1, 0, 1, 2] := st [] [0, 0] [] [2, 1, 0, 1, 2] Rd0

theorem c0_36 : cs.wordProd (0 :: nfs.getD 36 []) = cs.wordProd (nfs.getD (T 0 36) []) := by
  show cs.wordProd [0, 1, 0, 1, 2, 1, 0] = cs.wordProd [0, 1, 0, 1, 2, 1, 0]
  rfl

theorem c0_37 : cs.wordProd (0 :: nfs.getD 37 []) = cs.wordProd (nfs.getD (T 0 37) []) := by
  show cs.wordProd [0, 1, 0, 2, 1, 0, 1] = cs.wordProd [0, 1, 0, 2, 1, 0, 1]
  rfl

theorem c0_38 : cs.wordProd (0 :: nfs.getD 38 []) = cs.wordProd (nfs.getD (T 0 38) []) := by
  show cs.wordProd [0, 1, 2, 1, 0, 1, 2] = cs.wordProd [0, 1, 2, 1, 0, 1, 2]
  rfl

theorem c0_39 : cs.wordProd (0 :: nfs.getD 39 []) = cs.wordProd (nfs.getD (T 0 39) []) := by
  show cs.wordProd [0, 0, 1, 0, 1, 2, 1, 0] = cs.wordProd [1, 0, 1, 2, 1, 0]
  calc cs.wordProd [0, 0, 1, 0, 1, 2, 1, 0] = cs.wordProd [1, 0, 1, 2, 1, 0] := st [] [0, 0] [] [1, 0, 1, 2, 1, 0] Rd0

theorem c0_40 : cs.wordProd (0 :: nfs.getD 40 []) = cs.wordProd (nfs.getD (T 0 40) []) := by
  show cs.wordProd [0, 0, 1, 0, 2, 1, 0, 1] = cs.wordProd [1, 0, 2, 1, 0, 1]
  calc cs.wordProd [0, 0, 1, 0, 2, 1, 0, 1] = cs.wordProd [1, 0, 2, 1, 0, 1] := st [] [0, 0] [] [1, 0, 2, 1, 0, 1] Rd0

theorem c0_41 : cs.wordProd (0 :: nfs.getD 41 []) = cs.wordProd (nfs.getD (T 0 41) []) := by
  show cs.wordProd [0, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [1, 2, 1, 0, 1, 2]
  calc cs.wordProd [0, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [1, 2, 1, 0, 1, 2] := st [] [0, 0] [] [1, 2, 1, 0, 1, 2] Rd0

theorem c0_42 : cs.wordProd (0 :: nfs.getD 42 []) = cs.wordProd (nfs.getD (T 0 42) []) := by
  show cs.wordProd [0, 1, 0, 1, 2, 1, 0, 1] = cs.wordProd [0, 1, 0, 1, 2, 1, 0, 1]
  rfl

theorem c0_43 : cs.wordProd (0 :: nfs.getD 43 []) = cs.wordProd (nfs.getD (T 0 43) []) := by
  show cs.wordProd [0, 1, 0, 2, 1, 0, 1, 2] = cs.wordProd [0, 1, 0, 2, 1, 0, 1, 2]
  rfl

theorem c0_44 : cs.wordProd (0 :: nfs.getD 44 []) = cs.wordProd (nfs.getD (T 0 44) []) := by
  show cs.wordProd [0, 0, 1, 0, 1, 2, 1, 0, 1] = cs.wordProd [1, 0, 1, 2, 1, 0, 1]
  calc cs.wordProd [0, 0, 1, 0, 1, 2, 1, 0, 1] = cs.wordProd [1, 0, 1, 2, 1, 0, 1] := st [] [0, 0] [] [1, 0, 1, 2, 1, 0, 1] Rd0

theorem c0_45 : cs.wordProd (0 :: nfs.getD 45 []) = cs.wordProd (nfs.getD (T 0 45) []) := by
  show cs.wordProd [0, 0, 1, 0, 2, 1, 0, 1, 2] = cs.wordProd [1, 0, 2, 1, 0, 1, 2]
  calc cs.wordProd [0, 0, 1, 0, 2, 1, 0, 1, 2] = cs.wordProd [1, 0, 2, 1, 0, 1, 2] := st [] [0, 0] [] [1, 0, 2, 1, 0, 1, 2] Rd0

theorem c0_46 : cs.wordProd (0 :: nfs.getD 46 []) = cs.wordProd (nfs.getD (T 0 46) []) := by
  show cs.wordProd [0, 1, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [0, 1, 0, 1, 2, 1, 0, 1, 2]
  rfl

theorem c0_47 : cs.wordProd (0 :: nfs.getD 47 []) = cs.wordProd (nfs.getD (T 0 47) []) := by
  show cs.wordProd [0, 0, 1, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [1, 0, 1, 2, 1, 0, 1, 2]
  calc cs.wordProd [0, 0, 1, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [1, 0, 1, 2, 1, 0, 1, 2] := st [] [0, 0] [] [1, 0, 1, 2, 1, 0, 1, 2] Rd0

theorem c1_0 : cs.wordProd (1 :: nfs.getD 0 []) = cs.wordProd (nfs.getD (T 1 0) []) := by
  show cs.wordProd [1] = cs.wordProd [1]
  rfl

theorem c1_1 : cs.wordProd (1 :: nfs.getD 1 []) = cs.wordProd (nfs.getD (T 1 1) []) := by
  show cs.wordProd [1, 0] = cs.wordProd [1, 0]
  rfl

theorem c1_2 : cs.wordProd (1 :: nfs.getD 2 []) = cs.wordProd (nfs.getD (T 1 2) []) := by
  show cs.wordProd [1, 1] = cs.wordProd []
  calc cs.wordProd [1, 1] = cs.wordProd [] := st [] [1, 1] [] [] Rd1

theorem c1_3 : cs.wordProd (1 :: nfs.getD 3 []) = cs.wordProd (nfs.getD (T 1 3) []) := by
  show cs.wordProd [1, 2] = cs.wordProd [1, 2]
  rfl

theorem c1_4 : cs.wordProd (1 :: nfs.getD 4 []) = cs.wordProd (nfs.getD (T 1 4) []) := by
  show cs.wordProd [1, 0, 1] = cs.wordProd [1, 0, 1]
  rfl

theorem c1_5 : cs.wordProd (1 :: nfs.getD 5 []) = cs.wordProd (nfs.getD (T 1 5) []) := by
  show cs.wordProd [1, 0, 2] = cs.wordProd [1, 0, 2]
  rfl

theorem c1_6 : cs.wordProd (1 :: nfs.getD 6 []) = cs.wordProd (nfs.getD (T 1 6) []) := by
  show cs.wordProd [1, 1, 0] = cs.wordProd [0]
  calc cs.wordProd [1, 1, 0] = cs.wordProd [0] := st [] [1, 1] [] [0] Rd1

theorem c1_7 : cs.wordProd (1 :: nfs.getD 7 []) = cs.wordProd (nfs.getD (T 1 7) []) := by
  show cs.wordProd [1, 1, 2] = cs.wordProd [2]
  calc cs.wordProd [1, 1, 2] = cs.wordProd [2] := st [] [1, 1] [] [2] Rd1

theorem c1_8 : cs.wordProd (1 :: nfs.getD 8 []) = cs.wordProd (nfs.getD (T 1 8) []) := by
  show cs.wordProd [1, 2, 1] = cs.wordProd [1, 2, 1]
  rfl

theorem c1_9 : cs.wordProd (1 :: nfs.getD 9 []) = cs.wordProd (nfs.getD (T 1 9) []) := by
  show cs.wordProd [1, 0, 1, 0] = cs.wordProd [0, 1, 0, 1]
  calc cs.wordProd [1, 0, 1, 0] = cs.wordProd [0, 1, 0, 1] := st [] [1, 0, 1, 0] [0, 1, 0, 1] [] (B01).symm

theorem c1_10 : cs.wordProd (1 :: nfs.getD 10 []) = cs.wordProd (nfs.getD (T 1 10) []) := by
  show cs.wordProd [1, 0, 1, 2] = cs.wordProd [1, 0, 1, 2]
  rfl

theorem c1_11 : cs.wordProd (1 :: nfs.getD 11 []) = cs.wordProd (nfs.getD (T 1 11) []) := by
  show cs.wordProd [1, 0, 2, 1] = cs.wordProd [1, 0, 2, 1]
  rfl

theorem c1_12 : cs.wordProd (1 :: nfs.getD 12 []) = cs.wordProd (nfs.getD (T 1 12) []) := by
  show cs.wordProd [1, 1, 0, 1] = cs.wordProd [0, 1]
  calc cs.wordProd [1, 1, 0, 1] = cs.wordProd [0, 1] := st [] [1, 1] [] [0, 1] Rd1

theorem c1_13 : cs.wordProd (1 :: nfs.getD 13 []) = cs.wordProd (nfs.getD (T 1 13) []) := by
  show cs.wordProd [1, 1, 0, 2] = cs.wordProd [0, 2]
  calc cs.wordProd [1, 1, 0, 2] = cs.wordProd [0, 2] := st [] [1, 1] [] [0, 2] Rd1

theorem c1_14 : cs.wordProd (1 :: nfs.getD 14 []) = cs.wordProd (nfs.getD (T 1 14) []) := by
  show cs.wordProd [1, 1, 2, 1] = cs.wordProd [2, 1]
  calc cs.wordProd [1, 1, 2, 1] = cs.wordProd [2, 1] := st [] [1, 1] [] [2, 1] Rd1

theorem c1_15 : cs.wordProd (1 :: nfs.getD 15 []) = cs.wordProd (nfs.getD (T 1 15) []) := by
  show cs.wordProd [1, 2, 1, 0] = cs.wordProd [1, 2, 1, 0]
  rfl

theorem c1_16 : cs.wordProd (1 :: nfs.getD 16 []) = cs.wordProd (nfs.getD (T 1 16) []) := by
  show cs.wordProd [1, 0, 1, 0, 1] = cs.wordProd [0, 1, 0]
  calc cs.wordProd [1, 0, 1, 0, 1] = cs.wordProd [1, 1, 0, 1, 0] := st [1] [0, 1, 0, 1] [1, 0, 1, 0] [] B01
    _ = cs.wordProd [0, 1, 0] := st [] [1, 1] [] [0, 1, 0] Rd1

theorem c1_17 : cs.wordProd (1 :: nfs.getD 17 []) = cs.wordProd (nfs.getD (T 1 17) []) := by
  show cs.wordProd [1, 0, 1, 0, 2] = cs.wordProd [0, 1, 0, 1, 2]
  calc cs.wordProd [1, 0, 1, 0, 2] = cs.wordProd [0, 1, 0, 1, 2] := st [] [1, 0, 1, 0] [0, 1, 0, 1] [2] (B01).symm

theorem c1_18 : cs.wordProd (1 :: nfs.getD 18 []) = cs.wordProd (nfs.getD (T 1 18) []) := by
  show cs.wordProd [1, 0, 1, 2, 1] = cs.wordProd [1, 0, 1, 2, 1]
  rfl

theorem c1_19 : cs.wordProd (1 :: nfs.getD 19 []) = cs.wordProd (nfs.getD (T 1 19) []) := by
  show cs.wordProd [1, 0, 2, 1, 0] = cs.wordProd [1, 0, 2, 1, 0]
  rfl

theorem c1_20 : cs.wordProd (1 :: nfs.getD 20 []) = cs.wordProd (nfs.getD (T 1 20) []) := by
  show cs.wordProd [1, 1, 0, 1, 2] = cs.wordProd [0, 1, 2]
  calc cs.wordProd [1, 1, 0, 1, 2] = cs.wordProd [0, 1, 2] := st [] [1, 1] [] [0, 1, 2] Rd1

theorem c1_21 : cs.wordProd (1 :: nfs.getD 21 []) = cs.wordProd (nfs.getD (T 1 21) []) := by
  show cs.wordProd [1, 1, 0, 2, 1] = cs.wordProd [0, 2, 1]
  calc cs.wordProd [1, 1, 0, 2, 1] = cs.wordProd [0, 2, 1] := st [] [1, 1] [] [0, 2, 1] Rd1

theorem c1_22 : cs.wordProd (1 :: nfs.getD 22 []) = cs.wordProd (nfs.getD (T 1 22) []) := by
  show cs.wordProd [1, 1, 2, 1, 0] = cs.wordProd [2, 1, 0]
  calc cs.wordProd [1, 1, 2, 1, 0] = cs.wordProd [2, 1, 0] := st [] [1, 1] [] [2, 1, 0] Rd1

theorem c1_23 : cs.wordProd (1 :: nfs.getD 23 []) = cs.wordProd (nfs.getD (T 1 23) []) := by
  show cs.wordProd [1, 2, 1, 0, 1] = cs.wordProd [1, 2, 1, 0, 1]
  rfl

theorem c1_24 : cs.wordProd (1 :: nfs.getD 24 []) = cs.wordProd (nfs.getD (T 1 24) []) := by
  show cs.wordProd [1, 0, 1, 0, 1, 2] = cs.wordProd [0, 1, 0, 2]
  calc cs.wordProd [1, 0, 1, 0, 1, 2] = cs.wordProd [1, 1, 0, 1, 0, 2] := st [1] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01
    _ = cs.wordProd [0, 1, 0, 2] := st [] [1, 1] [] [0, 1, 0, 2] Rd1

theorem c1_25 : cs.wordProd (1 :: nfs.getD 25 []) = cs.wordProd (nfs.getD (T 1 25) []) := by
  show cs.wordProd [1, 0, 1, 0, 2, 1] = cs.wordProd [0, 1, 0, 1, 2, 1]
  calc cs.wordProd [1, 0, 1, 0, 2, 1] = cs.wordProd [0, 1, 0, 1, 2, 1] := st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1] (B01).symm

theorem c1_26 : cs.wordProd (1 :: nfs.getD 26 []) = cs.wordProd (nfs.getD (T 1 26) []) := by
  show cs.wordProd [1, 0, 1, 2, 1, 0] = cs.wordProd [1, 0, 1, 2, 1, 0]
  rfl

theorem c1_27 : cs.wordProd (1 :: nfs.getD 27 []) = cs.wordProd (nfs.getD (T 1 27) []) := by
  show cs.wordProd [1, 0, 2, 1, 0, 1] = cs.wordProd [1, 0, 2, 1, 0, 1]
  rfl

theorem c1_28 : cs.wordProd (1 :: nfs.getD 28 []) = cs.wordProd (nfs.getD (T 1 28) []) := by
  show cs.wordProd [1, 1, 0, 1, 2, 1] = cs.wordProd [0, 1, 2, 1]
  calc cs.wordProd [1, 1, 0, 1, 2, 1] = cs.wordProd [0, 1, 2, 1] := st [] [1, 1] [] [0, 1, 2, 1] Rd1

theorem c1_29 : cs.wordProd (1 :: nfs.getD 29 []) = cs.wordProd (nfs.getD (T 1 29) []) := by
  show cs.wordProd [1, 1, 0, 2, 1, 0] = cs.wordProd [0, 2, 1, 0]
  calc cs.wordProd [1, 1, 0, 2, 1, 0] = cs.wordProd [0, 2, 1, 0] := st [] [1, 1] [] [0, 2, 1, 0] Rd1

theorem c1_30 : cs.wordProd (1 :: nfs.getD 30 []) = cs.wordProd (nfs.getD (T 1 30) []) := by
  show cs.wordProd [1, 1, 2, 1, 0, 1] = cs.wordProd [2, 1, 0, 1]
  calc cs.wordProd [1, 1, 2, 1, 0, 1] = cs.wordProd [2, 1, 0, 1] := st [] [1, 1] [] [2, 1, 0, 1] Rd1

theorem c1_31 : cs.wordProd (1 :: nfs.getD 31 []) = cs.wordProd (nfs.getD (T 1 31) []) := by
  show cs.wordProd [1, 2, 1, 0, 1, 2] = cs.wordProd [1, 2, 1, 0, 1, 2]
  rfl

theorem c1_32 : cs.wordProd (1 :: nfs.getD 32 []) = cs.wordProd (nfs.getD (T 1 32) []) := by
  show cs.wordProd [1, 0, 1, 0, 1, 2, 1] = cs.wordProd [0, 1, 0, 2, 1]
  calc cs.wordProd [1, 0, 1, 0, 1, 2, 1] = cs.wordProd [1, 1, 0, 1, 0, 2, 1] := st [1] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1] B01
    _ = cs.wordProd [0, 1, 0, 2, 1] := st [] [1, 1] [] [0, 1, 0, 2, 1] Rd1

theorem c1_33 : cs.wordProd (1 :: nfs.getD 33 []) = cs.wordProd (nfs.getD (T 1 33) []) := by
  show cs.wordProd [1, 0, 1, 0, 2, 1, 0] = cs.wordProd [0, 1, 0, 1, 2, 1, 0]
  calc cs.wordProd [1, 0, 1, 0, 2, 1, 0] = cs.wordProd [0, 1, 0, 1, 2, 1, 0] := st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 0] (B01).symm

theorem c1_34 : cs.wordProd (1 :: nfs.getD 34 []) = cs.wordProd (nfs.getD (T 1 34) []) := by
  show cs.wordProd [1, 0, 1, 2, 1, 0, 1] = cs.wordProd [1, 0, 1, 2, 1, 0, 1]
  rfl

theorem c1_35 : cs.wordProd (1 :: nfs.getD 35 []) = cs.wordProd (nfs.getD (T 1 35) []) := by
  show cs.wordProd [1, 0, 2, 1, 0, 1, 2] = cs.wordProd [1, 0, 2, 1, 0, 1, 2]
  rfl

theorem c1_36 : cs.wordProd (1 :: nfs.getD 36 []) = cs.wordProd (nfs.getD (T 1 36) []) := by
  show cs.wordProd [1, 1, 0, 1, 2, 1, 0] = cs.wordProd [0, 1, 2, 1, 0]
  calc cs.wordProd [1, 1, 0, 1, 2, 1, 0] = cs.wordProd [0, 1, 2, 1, 0] := st [] [1, 1] [] [0, 1, 2, 1, 0] Rd1

theorem c1_37 : cs.wordProd (1 :: nfs.getD 37 []) = cs.wordProd (nfs.getD (T 1 37) []) := by
  show cs.wordProd [1, 1, 0, 2, 1, 0, 1] = cs.wordProd [0, 2, 1, 0, 1]
  calc cs.wordProd [1, 1, 0, 2, 1, 0, 1] = cs.wordProd [0, 2, 1, 0, 1] := st [] [1, 1] [] [0, 2, 1, 0, 1] Rd1

theorem c1_38 : cs.wordProd (1 :: nfs.getD 38 []) = cs.wordProd (nfs.getD (T 1 38) []) := by
  show cs.wordProd [1, 1, 2, 1, 0, 1, 2] = cs.wordProd [2, 1, 0, 1, 2]
  calc cs.wordProd [1, 1, 2, 1, 0, 1, 2] = cs.wordProd [2, 1, 0, 1, 2] := st [] [1, 1] [] [2, 1, 0, 1, 2] Rd1

theorem c1_39 : cs.wordProd (1 :: nfs.getD 39 []) = cs.wordProd (nfs.getD (T 1 39) []) := by
  show cs.wordProd [1, 0, 1, 0, 1, 2, 1, 0] = cs.wordProd [0, 1, 0, 2, 1, 0]
  calc cs.wordProd [1, 0, 1, 0, 1, 2, 1, 0] = cs.wordProd [1, 1, 0, 1, 0, 2, 1, 0] := st [1] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0] B01
    _ = cs.wordProd [0, 1, 0, 2, 1, 0] := st [] [1, 1] [] [0, 1, 0, 2, 1, 0] Rd1

theorem c1_40 : cs.wordProd (1 :: nfs.getD 40 []) = cs.wordProd (nfs.getD (T 1 40) []) := by
  show cs.wordProd [1, 0, 1, 0, 2, 1, 0, 1] = cs.wordProd [0, 1, 0, 1, 2, 1, 0, 1]
  calc cs.wordProd [1, 0, 1, 0, 2, 1, 0, 1] = cs.wordProd [0, 1, 0, 1, 2, 1, 0, 1] := st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 0, 1] (B01).symm

theorem c1_41 : cs.wordProd (1 :: nfs.getD 41 []) = cs.wordProd (nfs.getD (T 1 41) []) := by
  show cs.wordProd [1, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [1, 0, 1, 2, 1, 0, 1, 2]
  rfl

theorem c1_42 : cs.wordProd (1 :: nfs.getD 42 []) = cs.wordProd (nfs.getD (T 1 42) []) := by
  show cs.wordProd [1, 1, 0, 1, 2, 1, 0, 1] = cs.wordProd [0, 1, 2, 1, 0, 1]
  calc cs.wordProd [1, 1, 0, 1, 2, 1, 0, 1] = cs.wordProd [0, 1, 2, 1, 0, 1] := st [] [1, 1] [] [0, 1, 2, 1, 0, 1] Rd1

theorem c1_43 : cs.wordProd (1 :: nfs.getD 43 []) = cs.wordProd (nfs.getD (T 1 43) []) := by
  show cs.wordProd [1, 1, 0, 2, 1, 0, 1, 2] = cs.wordProd [0, 2, 1, 0, 1, 2]
  calc cs.wordProd [1, 1, 0, 2, 1, 0, 1, 2] = cs.wordProd [0, 2, 1, 0, 1, 2] := st [] [1, 1] [] [0, 2, 1, 0, 1, 2] Rd1

theorem c1_44 : cs.wordProd (1 :: nfs.getD 44 []) = cs.wordProd (nfs.getD (T 1 44) []) := by
  show cs.wordProd [1, 0, 1, 0, 1, 2, 1, 0, 1] = cs.wordProd [0, 1, 0, 2, 1, 0, 1]
  calc cs.wordProd [1, 0, 1, 0, 1, 2, 1, 0, 1] = cs.wordProd [1, 1, 0, 1, 0, 2, 1, 0, 1] := st [1] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0, 1] B01
    _ = cs.wordProd [0, 1, 0, 2, 1, 0, 1] := st [] [1, 1] [] [0, 1, 0, 2, 1, 0, 1] Rd1

theorem c1_45 : cs.wordProd (1 :: nfs.getD 45 []) = cs.wordProd (nfs.getD (T 1 45) []) := by
  show cs.wordProd [1, 0, 1, 0, 2, 1, 0, 1, 2] = cs.wordProd [0, 1, 0, 1, 2, 1, 0, 1, 2]
  calc cs.wordProd [1, 0, 1, 0, 2, 1, 0, 1, 2] = cs.wordProd [0, 1, 0, 1, 2, 1, 0, 1, 2] := st [] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 0, 1, 2] (B01).symm

theorem c1_46 : cs.wordProd (1 :: nfs.getD 46 []) = cs.wordProd (nfs.getD (T 1 46) []) := by
  show cs.wordProd [1, 1, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [0, 1, 2, 1, 0, 1, 2]
  calc cs.wordProd [1, 1, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [0, 1, 2, 1, 0, 1, 2] := st [] [1, 1] [] [0, 1, 2, 1, 0, 1, 2] Rd1

theorem c1_47 : cs.wordProd (1 :: nfs.getD 47 []) = cs.wordProd (nfs.getD (T 1 47) []) := by
  show cs.wordProd [1, 0, 1, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [0, 1, 0, 2, 1, 0, 1, 2]
  calc cs.wordProd [1, 0, 1, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [1, 1, 0, 1, 0, 2, 1, 0, 1, 2] := st [1] [0, 1, 0, 1] [1, 0, 1, 0] [2, 1, 0, 1, 2] B01
    _ = cs.wordProd [0, 1, 0, 2, 1, 0, 1, 2] := st [] [1, 1] [] [0, 1, 0, 2, 1, 0, 1, 2] Rd1

theorem c2_0 : cs.wordProd (2 :: nfs.getD 0 []) = cs.wordProd (nfs.getD (T 2 0) []) := by
  show cs.wordProd [2] = cs.wordProd [2]
  rfl

theorem c2_1 : cs.wordProd (2 :: nfs.getD 1 []) = cs.wordProd (nfs.getD (T 2 1) []) := by
  show cs.wordProd [2, 0] = cs.wordProd [0, 2]
  calc cs.wordProd [2, 0] = cs.wordProd [0, 2] := st [] [2, 0] [0, 2] [] (B02).symm

theorem c2_2 : cs.wordProd (2 :: nfs.getD 2 []) = cs.wordProd (nfs.getD (T 2 2) []) := by
  show cs.wordProd [2, 1] = cs.wordProd [2, 1]
  rfl

theorem c2_3 : cs.wordProd (2 :: nfs.getD 3 []) = cs.wordProd (nfs.getD (T 2 3) []) := by
  show cs.wordProd [2, 2] = cs.wordProd []
  calc cs.wordProd [2, 2] = cs.wordProd [] := st [] [2, 2] [] [] Rd2

theorem c2_4 : cs.wordProd (2 :: nfs.getD 4 []) = cs.wordProd (nfs.getD (T 2 4) []) := by
  show cs.wordProd [2, 0, 1] = cs.wordProd [0, 2, 1]
  calc cs.wordProd [2, 0, 1] = cs.wordProd [0, 2, 1] := st [] [2, 0] [0, 2] [1] (B02).symm

theorem c2_5 : cs.wordProd (2 :: nfs.getD 5 []) = cs.wordProd (nfs.getD (T 2 5) []) := by
  show cs.wordProd [2, 0, 2] = cs.wordProd [0]
  calc cs.wordProd [2, 0, 2] = cs.wordProd [2, 2, 0] := st [2] [0, 2] [2, 0] [] B02
    _ = cs.wordProd [0] := st [] [2, 2] [] [0] Rd2

theorem c2_6 : cs.wordProd (2 :: nfs.getD 6 []) = cs.wordProd (nfs.getD (T 2 6) []) := by
  show cs.wordProd [2, 1, 0] = cs.wordProd [2, 1, 0]
  rfl

theorem c2_7 : cs.wordProd (2 :: nfs.getD 7 []) = cs.wordProd (nfs.getD (T 2 7) []) := by
  show cs.wordProd [2, 1, 2] = cs.wordProd [1, 2, 1]
  calc cs.wordProd [2, 1, 2] = cs.wordProd [1, 2, 1] := st [] [2, 1, 2] [1, 2, 1] [] B12

theorem c2_8 : cs.wordProd (2 :: nfs.getD 8 []) = cs.wordProd (nfs.getD (T 2 8) []) := by
  show cs.wordProd [2, 2, 1] = cs.wordProd [1]
  calc cs.wordProd [2, 2, 1] = cs.wordProd [1] := st [] [2, 2] [] [1] Rd2

theorem c2_9 : cs.wordProd (2 :: nfs.getD 9 []) = cs.wordProd (nfs.getD (T 2 9) []) := by
  show cs.wordProd [2, 0, 1, 0] = cs.wordProd [0, 2, 1, 0]
  calc cs.wordProd [2, 0, 1, 0] = cs.wordProd [0, 2, 1, 0] := st [] [2, 0] [0, 2] [1, 0] (B02).symm

theorem c2_10 : cs.wordProd (2 :: nfs.getD 10 []) = cs.wordProd (nfs.getD (T 2 10) []) := by
  show cs.wordProd [2, 0, 1, 2] = cs.wordProd [0, 1, 2, 1]
  calc cs.wordProd [2, 0, 1, 2] = cs.wordProd [0, 2, 1, 2] := st [] [2, 0] [0, 2] [1, 2] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1] := st [0] [2, 1, 2] [1, 2, 1] [] B12

theorem c2_11 : cs.wordProd (2 :: nfs.getD 11 []) = cs.wordProd (nfs.getD (T 2 11) []) := by
  show cs.wordProd [2, 0, 2, 1] = cs.wordProd [0, 1]
  calc cs.wordProd [2, 0, 2, 1] = cs.wordProd [2, 2, 0, 1] := st [2] [0, 2] [2, 0] [1] B02
    _ = cs.wordProd [0, 1] := st [] [2, 2] [] [0, 1] Rd2

theorem c2_12 : cs.wordProd (2 :: nfs.getD 12 []) = cs.wordProd (nfs.getD (T 2 12) []) := by
  show cs.wordProd [2, 1, 0, 1] = cs.wordProd [2, 1, 0, 1]
  rfl

theorem c2_13 : cs.wordProd (2 :: nfs.getD 13 []) = cs.wordProd (nfs.getD (T 2 13) []) := by
  show cs.wordProd [2, 1, 0, 2] = cs.wordProd [1, 2, 1, 0]
  calc cs.wordProd [2, 1, 0, 2] = cs.wordProd [2, 1, 2, 0] := st [2, 1] [0, 2] [2, 0] [] B02
    _ = cs.wordProd [1, 2, 1, 0] := st [] [2, 1, 2] [1, 2, 1] [0] B12

theorem c2_14 : cs.wordProd (2 :: nfs.getD 14 []) = cs.wordProd (nfs.getD (T 2 14) []) := by
  show cs.wordProd [2, 1, 2, 1] = cs.wordProd [1, 2]
  calc cs.wordProd [2, 1, 2, 1] = cs.wordProd [1, 2, 1, 1] := st [] [2, 1, 2] [1, 2, 1] [1] B12
    _ = cs.wordProd [1, 2] := st [1, 2] [1, 1] [] [] Rd1

theorem c2_15 : cs.wordProd (2 :: nfs.getD 15 []) = cs.wordProd (nfs.getD (T 2 15) []) := by
  show cs.wordProd [2, 2, 1, 0] = cs.wordProd [1, 0]
  calc cs.wordProd [2, 2, 1, 0] = cs.wordProd [1, 0] := st [] [2, 2] [] [1, 0] Rd2

theorem c2_16 : cs.wordProd (2 :: nfs.getD 16 []) = cs.wordProd (nfs.getD (T 2 16) []) := by
  show cs.wordProd [2, 0, 1, 0, 1] = cs.wordProd [0, 2, 1, 0, 1]
  calc cs.wordProd [2, 0, 1, 0, 1] = cs.wordProd [0, 2, 1, 0, 1] := st [] [2, 0] [0, 2] [1, 0, 1] (B02).symm

theorem c2_17 : cs.wordProd (2 :: nfs.getD 17 []) = cs.wordProd (nfs.getD (T 2 17) []) := by
  show cs.wordProd [2, 0, 1, 0, 2] = cs.wordProd [0, 1, 2, 1, 0]
  calc cs.wordProd [2, 0, 1, 0, 2] = cs.wordProd [2, 0, 1, 2, 0] := st [2, 0, 1] [0, 2] [2, 0] [] B02
    _ = cs.wordProd [0, 2, 1, 2, 0] := st [] [2, 0] [0, 2] [1, 2, 0] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 0] := st [0] [2, 1, 2] [1, 2, 1] [0] B12

theorem c2_18 : cs.wordProd (2 :: nfs.getD 18 []) = cs.wordProd (nfs.getD (T 2 18) []) := by
  show cs.wordProd [2, 0, 1, 2, 1] = cs.wordProd [0, 1, 2]
  calc cs.wordProd [2, 0, 1, 2, 1] = cs.wordProd [0, 2, 1, 2, 1] := st [] [2, 0] [0, 2] [1, 2, 1] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 1] := st [0] [2, 1, 2] [1, 2, 1] [1] B12
    _ = cs.wordProd [0, 1, 2] := st [0, 1, 2] [1, 1] [] [] Rd1

theorem c2_19 : cs.wordProd (2 :: nfs.getD 19 []) = cs.wordProd (nfs.getD (T 2 19) []) := by
  show cs.wordProd [2, 0, 2, 1, 0] = cs.wordProd [0, 1, 0]
  calc cs.wordProd [2, 0, 2, 1, 0] = cs.wordProd [2, 2, 0, 1, 0] := st [2] [0, 2] [2, 0] [1, 0] B02
    _ = cs.wordProd [0, 1, 0] := st [] [2, 2] [] [0, 1, 0] Rd2

theorem c2_20 : cs.wordProd (2 :: nfs.getD 20 []) = cs.wordProd (nfs.getD (T 2 20) []) := by
  show cs.wordProd [2, 1, 0, 1, 2] = cs.wordProd [2, 1, 0, 1, 2]
  rfl

theorem c2_21 : cs.wordProd (2 :: nfs.getD 21 []) = cs.wordProd (nfs.getD (T 2 21) []) := by
  show cs.wordProd [2, 1, 0, 2, 1] = cs.wordProd [1, 2, 1, 0, 1]
  calc cs.wordProd [2, 1, 0, 2, 1] = cs.wordProd [2, 1, 2, 0, 1] := st [2, 1] [0, 2] [2, 0] [1] B02
    _ = cs.wordProd [1, 2, 1, 0, 1] := st [] [2, 1, 2] [1, 2, 1] [0, 1] B12

theorem c2_22 : cs.wordProd (2 :: nfs.getD 22 []) = cs.wordProd (nfs.getD (T 2 22) []) := by
  show cs.wordProd [2, 1, 2, 1, 0] = cs.wordProd [1, 0, 2]
  calc cs.wordProd [2, 1, 2, 1, 0] = cs.wordProd [1, 2, 1, 1, 0] := st [] [2, 1, 2] [1, 2, 1] [1, 0] B12
    _ = cs.wordProd [1, 2, 0] := st [1, 2] [1, 1] [] [0] Rd1
    _ = cs.wordProd [1, 0, 2] := st [1] [2, 0] [0, 2] [] (B02).symm

theorem c2_23 : cs.wordProd (2 :: nfs.getD 23 []) = cs.wordProd (nfs.getD (T 2 23) []) := by
  show cs.wordProd [2, 2, 1, 0, 1] = cs.wordProd [1, 0, 1]
  calc cs.wordProd [2, 2, 1, 0, 1] = cs.wordProd [1, 0, 1] := st [] [2, 2] [] [1, 0, 1] Rd2

theorem c2_24 : cs.wordProd (2 :: nfs.getD 24 []) = cs.wordProd (nfs.getD (T 2 24) []) := by
  show cs.wordProd [2, 0, 1, 0, 1, 2] = cs.wordProd [0, 2, 1, 0, 1, 2]
  calc cs.wordProd [2, 0, 1, 0, 1, 2] = cs.wordProd [0, 2, 1, 0, 1, 2] := st [] [2, 0] [0, 2] [1, 0, 1, 2] (B02).symm

theorem c2_25 : cs.wordProd (2 :: nfs.getD 25 []) = cs.wordProd (nfs.getD (T 2 25) []) := by
  show cs.wordProd [2, 0, 1, 0, 2, 1] = cs.wordProd [0, 1, 2, 1, 0, 1]
  calc cs.wordProd [2, 0, 1, 0, 2, 1] = cs.wordProd [2, 0, 1, 2, 0, 1] := st [2, 0, 1] [0, 2] [2, 0] [1] B02
    _ = cs.wordProd [0, 2, 1, 2, 0, 1] := st [] [2, 0] [0, 2] [1, 2, 0, 1] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 0, 1] := st [0] [2, 1, 2] [1, 2, 1] [0, 1] B12

theorem c2_26 : cs.wordProd (2 :: nfs.getD 26 []) = cs.wordProd (nfs.getD (T 2 26) []) := by
  show cs.wordProd [2, 0, 1, 2, 1, 0] = cs.wordProd [0, 1, 0, 2]
  calc cs.wordProd [2, 0, 1, 2, 1, 0] = cs.wordProd [0, 2, 1, 2, 1, 0] := st [] [2, 0] [0, 2] [1, 2, 1, 0] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 1, 0] := st [0] [2, 1, 2] [1, 2, 1] [1, 0] B12
    _ = cs.wordProd [0, 1, 2, 0] := st [0, 1, 2] [1, 1] [] [0] Rd1
    _ = cs.wordProd [0, 1, 0, 2] := st [0, 1] [2, 0] [0, 2] [] (B02).symm

theorem c2_27 : cs.wordProd (2 :: nfs.getD 27 []) = cs.wordProd (nfs.getD (T 2 27) []) := by
  show cs.wordProd [2, 0, 2, 1, 0, 1] = cs.wordProd [0, 1, 0, 1]
  calc cs.wordProd [2, 0, 2, 1, 0, 1] = cs.wordProd [2, 2, 0, 1, 0, 1] := st [2] [0, 2] [2, 0] [1, 0, 1] B02
    _ = cs.wordProd [0, 1, 0, 1] := st [] [2, 2] [] [0, 1, 0, 1] Rd2

theorem c2_28 : cs.wordProd (2 :: nfs.getD 28 []) = cs.wordProd (nfs.getD (T 2 28) []) := by
  show cs.wordProd [2, 1, 0, 1, 2, 1] = cs.wordProd [1, 2, 1, 0, 1, 2]
  calc cs.wordProd [2, 1, 0, 1, 2, 1] = cs.wordProd [2, 1, 0, 2, 1, 2] := st [2, 1, 0] [1, 2, 1] [2, 1, 2] [] (B12).symm
    _ = cs.wordProd [2, 1, 2, 0, 1, 2] := st [2, 1] [0, 2] [2, 0] [1, 2] B02
    _ = cs.wordProd [1, 2, 1, 0, 1, 2] := st [] [2, 1, 2] [1, 2, 1] [0, 1, 2] B12

theorem c2_29 : cs.wordProd (2 :: nfs.getD 29 []) = cs.wordProd (nfs.getD (T 2 29) []) := by
  show cs.wordProd [2, 1, 0, 2, 1, 0] = cs.wordProd [1, 0, 2, 1, 0, 1]
  calc cs.wordProd [2, 1, 0, 2, 1, 0] = cs.wordProd [2, 1, 2, 0, 1, 0] := st [2, 1] [0, 2] [2, 0] [1, 0] B02
    _ = cs.wordProd [1, 2, 1, 0, 1, 0] := st [] [2, 1, 2] [1, 2, 1] [0, 1, 0] B12
    _ = cs.wordProd [1, 2, 0, 1, 0, 1] := st [1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] (B01).symm
    _ = cs.wordProd [1, 0, 2, 1, 0, 1] := st [1] [2, 0] [0, 2] [1, 0, 1] (B02).symm

theorem c2_30 : cs.wordProd (2 :: nfs.getD 30 []) = cs.wordProd (nfs.getD (T 2 30) []) := by
  show cs.wordProd [2, 1, 2, 1, 0, 1] = cs.wordProd [1, 0, 2, 1]
  calc cs.wordProd [2, 1, 2, 1, 0, 1] = cs.wordProd [1, 2, 1, 1, 0, 1] := st [] [2, 1, 2] [1, 2, 1] [1, 0, 1] B12
    _ = cs.wordProd [1, 2, 0, 1] := st [1, 2] [1, 1] [] [0, 1] Rd1
    _ = cs.wordProd [1, 0, 2, 1] := st [1] [2, 0] [0, 2] [1] (B02).symm

theorem c2_31 : cs.wordProd (2 :: nfs.getD 31 []) = cs.wordProd (nfs.getD (T 2 31) []) := by
  show cs.wordProd [2, 2, 1, 0, 1, 2] = cs.wordProd [1, 0, 1, 2]
  calc cs.wordProd [2, 2, 1, 0, 1, 2] = cs.wordProd [1, 0, 1, 2] := st [] [2, 2] [] [1, 0, 1, 2] Rd2

theorem c2_32 : cs.wordProd (2 :: nfs.getD 32 []) = cs.wordProd (nfs.getD (T 2 32) []) := by
  show cs.wordProd [2, 0, 1, 0, 1, 2, 1] = cs.wordProd [0, 1, 2, 1, 0, 1, 2]
  calc cs.wordProd [2, 0, 1, 0, 1, 2, 1] = cs.wordProd [0, 2, 1, 0, 1, 2, 1] := st [] [2, 0] [0, 2] [1, 0, 1, 2, 1] (B02).symm
    _ = cs.wordProd [0, 2, 1, 0, 2, 1, 2] := st [0, 2, 1, 0] [1, 2, 1] [2, 1, 2] [] (B12).symm
    _ = cs.wordProd [0, 2, 1, 2, 0, 1, 2] := st [0, 2, 1] [0, 2] [2, 0] [1, 2] B02
    _ = cs.wordProd [0, 1, 2, 1, 0, 1, 2] := st [0] [2, 1, 2] [1, 2, 1] [0, 1, 2] B12

theorem c2_33 : cs.wordProd (2 :: nfs.getD 33 []) = cs.wordProd (nfs.getD (T 2 33) []) := by
  show cs.wordProd [2, 0, 1, 0, 2, 1, 0] = cs.wordProd [0, 1, 0, 2, 1, 0, 1]
  calc cs.wordProd [2, 0, 1, 0, 2, 1, 0] = cs.wordProd [2, 0, 1, 2, 0, 1, 0] := st [2, 0, 1] [0, 2] [2, 0] [1, 0] B02
    _ = cs.wordProd [0, 2, 1, 2, 0, 1, 0] := st [] [2, 0] [0, 2] [1, 2, 0, 1, 0] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 0, 1, 0] := st [0] [2, 1, 2] [1, 2, 1] [0, 1, 0] B12
    _ = cs.wordProd [0, 1, 2, 0, 1, 0, 1] := st [0, 1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [] (B01).symm
    _ = cs.wordProd [0, 1, 0, 2, 1, 0, 1] := st [0, 1] [2, 0] [0, 2] [1, 0, 1] (B02).symm

theorem c2_34 : cs.wordProd (2 :: nfs.getD 34 []) = cs.wordProd (nfs.getD (T 2 34) []) := by
  show cs.wordProd [2, 0, 1, 2, 1, 0, 1] = cs.wordProd [0, 1, 0, 2, 1]
  calc cs.wordProd [2, 0, 1, 2, 1, 0, 1] = cs.wordProd [0, 2, 1, 2, 1, 0, 1] := st [] [2, 0] [0, 2] [1, 2, 1, 0, 1] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 1, 0, 1] := st [0] [2, 1, 2] [1, 2, 1] [1, 0, 1] B12
    _ = cs.wordProd [0, 1, 2, 0, 1] := st [0, 1, 2] [1, 1] [] [0, 1] Rd1
    _ = cs.wordProd [0, 1, 0, 2, 1] := st [0, 1] [2, 0] [0, 2] [1] (B02).symm

theorem c2_35 : cs.wordProd (2 :: nfs.getD 35 []) = cs.wordProd (nfs.getD (T 2 35) []) := by
  show cs.wordProd [2, 0, 2, 1, 0, 1, 2] = cs.wordProd [0, 1, 0, 1, 2]
  calc cs.wordProd [2, 0, 2, 1, 0, 1, 2] = cs.wordProd [2, 2, 0, 1, 0, 1, 2] := st [2] [0, 2] [2, 0] [1, 0, 1, 2] B02
    _ = cs.wordProd [0, 1, 0, 1, 2] := st [] [2, 2] [] [0, 1, 0, 1, 2] Rd2

theorem c2_36 : cs.wordProd (2 :: nfs.getD 36 []) = cs.wordProd (nfs.getD (T 2 36) []) := by
  show cs.wordProd [2, 1, 0, 1, 2, 1, 0] = cs.wordProd [1, 0, 2, 1, 0, 1, 2]
  calc cs.wordProd [2, 1, 0, 1, 2, 1, 0] = cs.wordProd [2, 1, 0, 2, 1, 2, 0] := st [2, 1, 0] [1, 2, 1] [2, 1, 2] [0] (B12).symm
    _ = cs.wordProd [2, 1, 2, 0, 1, 2, 0] := st [2, 1] [0, 2] [2, 0] [1, 2, 0] B02
    _ = cs.wordProd [2, 1, 2, 0, 1, 0, 2] := st [2, 1, 2, 0, 1] [2, 0] [0, 2] [] (B02).symm
    _ = cs.wordProd [1, 2, 1, 0, 1, 0, 2] := st [] [2, 1, 2] [1, 2, 1] [0, 1, 0, 2] B12
    _ = cs.wordProd [1, 2, 0, 1, 0, 1, 2] := st [1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2] (B01).symm
    _ = cs.wordProd [1, 0, 2, 1, 0, 1, 2] := st [1] [2, 0] [0, 2] [1, 0, 1, 2] (B02).symm

theorem c2_37 : cs.wordProd (2 :: nfs.getD 37 []) = cs.wordProd (nfs.getD (T 2 37) []) := by
  show cs.wordProd [2, 1, 0, 2, 1, 0, 1] = cs.wordProd [1, 0, 2, 1, 0]
  calc cs.wordProd [2, 1, 0, 2, 1, 0, 1] = cs.wordProd [2, 1, 2, 0, 1, 0, 1] := st [2, 1] [0, 2] [2, 0] [1, 0, 1] B02
    _ = cs.wordProd [2, 1, 2, 1, 0, 1, 0] := st [2, 1, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01
    _ = cs.wordProd [1, 2, 1, 1, 0, 1, 0] := st [] [2, 1, 2] [1, 2, 1] [1, 0, 1, 0] B12
    _ = cs.wordProd [1, 2, 0, 1, 0] := st [1, 2] [1, 1] [] [0, 1, 0] Rd1
    _ = cs.wordProd [1, 0, 2, 1, 0] := st [1] [2, 0] [0, 2] [1, 0] (B02).symm

theorem c2_38 : cs.wordProd (2 :: nfs.getD 38 []) = cs.wordProd (nfs.getD (T 2 38) []) := by
  show cs.wordProd [2, 1, 2, 1, 0, 1, 2] = cs.wordProd [1, 0, 1, 2, 1]
  calc cs.wordProd [2, 1, 2, 1, 0, 1, 2] = cs.wordProd [1, 2, 1, 1, 0, 1, 2] := st [] [2, 1, 2] [1, 2, 1] [1, 0, 1, 2] B12
    _ = cs.wordProd [1, 2, 0, 1, 2] := st [1, 2] [1, 1] [] [0, 1, 2] Rd1
    _ = cs.wordProd [1, 0, 2, 1, 2] := st [1] [2, 0] [0, 2] [1, 2] (B02).symm
    _ = cs.wordProd [1, 0, 1, 2, 1] := st [1, 0] [2, 1, 2] [1, 2, 1] [] B12

theorem c2_39 : cs.wordProd (2 :: nfs.getD 39 []) = cs.wordProd (nfs.getD (T 2 39) []) := by
  show cs.wordProd [2, 0, 1, 0, 1, 2, 1, 0] = cs.wordProd [0, 1, 0, 2, 1, 0, 1, 2]
  calc cs.wordProd [2, 0, 1, 0, 1, 2, 1, 0] = cs.wordProd [0, 2, 1, 0, 1, 2, 1, 0] := st [] [2, 0] [0, 2] [1, 0, 1, 2, 1, 0] (B02).symm
    _ = cs.wordProd [0, 2, 1, 0, 2, 1, 2, 0] := st [0, 2, 1, 0] [1, 2, 1] [2, 1, 2] [0] (B12).symm
    _ = cs.wordProd [0, 2, 1, 2, 0, 1, 2, 0] := st [0, 2, 1] [0, 2] [2, 0] [1, 2, 0] B02
    _ = cs.wordProd [0, 2, 1, 2, 0, 1, 0, 2] := st [0, 2, 1, 2, 0, 1] [2, 0] [0, 2] [] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 0, 1, 0, 2] := st [0] [2, 1, 2] [1, 2, 1] [0, 1, 0, 2] B12
    _ = cs.wordProd [0, 1, 2, 0, 1, 0, 1, 2] := st [0, 1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2] (B01).symm
    _ = cs.wordProd [0, 1, 0, 2, 1, 0, 1, 2] := st [0, 1] [2, 0] [0, 2] [1, 0, 1, 2] (B02).symm

theorem c2_40 : cs.wordProd (2 :: nfs.getD 40 []) = cs.wordProd (nfs.getD (T 2 40) []) := by
  show cs.wordProd [2, 0, 1, 0, 2, 1, 0, 1] = cs.wordProd [0, 1, 0, 2, 1, 0]
  calc cs.wordProd [2, 0, 1, 0, 2, 1, 0, 1] = cs.wordProd [2, 0, 1, 2, 0, 1, 0, 1] := st [2, 0, 1] [0, 2] [2, 0] [1, 0, 1] B02
    _ = cs.wordProd [2, 0, 1, 2, 1, 0, 1, 0] := st [2, 0, 1, 2] [0, 1, 0, 1] [1, 0, 1, 0] [] B01
    _ = cs.wordProd [0, 2, 1, 2, 1, 0, 1, 0] := st [] [2, 0] [0, 2] [1, 2, 1, 0, 1, 0] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 1, 0, 1, 0] := st [0] [2, 1, 2] [1, 2, 1] [1, 0, 1, 0] B12
    _ = cs.wordProd [0, 1, 2, 0, 1, 0] := st [0, 1, 2] [1, 1] [] [0, 1, 0] Rd1
    _ = cs.wordProd [0, 1, 0, 2, 1, 0] := st [0, 1] [2, 0] [0, 2] [1, 0] (B02).symm

theorem c2_41 : cs.wordProd (2 :: nfs.getD 41 []) = cs.wordProd (nfs.getD (T 2 41) []) := by
  show cs.wordProd [2, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [0, 1, 0, 1, 2, 1]
  calc cs.wordProd [2, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [0, 2, 1, 2, 1, 0, 1, 2] := st [] [2, 0] [0, 2] [1, 2, 1, 0, 1, 2] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 1, 0, 1, 2] := st [0] [2, 1, 2] [1, 2, 1] [1, 0, 1, 2] B12
    _ = cs.wordProd [0, 1, 2, 0, 1, 2] := st [0, 1, 2] [1, 1] [] [0, 1, 2] Rd1
    _ = cs.wordProd [0, 1, 0, 2, 1, 2] := st [0, 1] [2, 0] [0, 2] [1, 2] (B02).symm
    _ = cs.wordProd [0, 1, 0, 1, 2, 1] := st [0, 1, 0] [2, 1, 2] [1, 2, 1] [] B12

theorem c2_42 : cs.wordProd (2 :: nfs.getD 42 []) = cs.wordProd (nfs.getD (T 2 42) []) := by
  show cs.wordProd [2, 1, 0, 1, 2, 1, 0, 1] = cs.wordProd [1, 0, 1, 2, 1, 0, 1, 2]
  calc cs.wordProd [2, 1, 0, 1, 2, 1, 0, 1] = cs.wordProd [2, 1, 0, 2, 1, 2, 0, 1] := st [2, 1, 0] [1, 2, 1] [2, 1, 2] [0, 1] (B12).symm
    _ = cs.wordProd [2, 1, 2, 0, 1, 2, 0, 1] := st [2, 1] [0, 2] [2, 0] [1, 2, 0, 1] B02
    _ = cs.wordProd [2, 1, 2, 0, 1, 0, 2, 1] := st [2, 1, 2, 0, 1] [2, 0] [0, 2] [1] (B02).symm
    _ = cs.wordProd [1, 2, 1, 0, 1, 0, 2, 1] := st [] [2, 1, 2] [1, 2, 1] [0, 1, 0, 2, 1] B12
    _ = cs.wordProd [1, 2, 0, 1, 0, 1, 2, 1] := st [1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1] (B01).symm
    _ = cs.wordProd [1, 0, 2, 1, 0, 1, 2, 1] := st [1] [2, 0] [0, 2] [1, 0, 1, 2, 1] (B02).symm
    _ = cs.wordProd [1, 0, 2, 1, 0, 2, 1, 2] := st [1, 0, 2, 1, 0] [1, 2, 1] [2, 1, 2] [] (B12).symm
    _ = cs.wordProd [1, 0, 2, 1, 2, 0, 1, 2] := st [1, 0, 2, 1] [0, 2] [2, 0] [1, 2] B02
    _ = cs.wordProd [1, 0, 1, 2, 1, 0, 1, 2] := st [1, 0] [2, 1, 2] [1, 2, 1] [0, 1, 2] B12

theorem c2_43 : cs.wordProd (2 :: nfs.getD 43 []) = cs.wordProd (nfs.getD (T 2 43) []) := by
  show cs.wordProd [2, 1, 0, 2, 1, 0, 1, 2] = cs.wordProd [1, 0, 1, 2, 1, 0]
  calc cs.wordProd [2, 1, 0, 2, 1, 0, 1, 2] = cs.wordProd [2, 1, 2, 0, 1, 0, 1, 2] := st [2, 1] [0, 2] [2, 0] [1, 0, 1, 2] B02
    _ = cs.wordProd [2, 1, 2, 1, 0, 1, 0, 2] := st [2, 1, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01
    _ = cs.wordProd [2, 1, 2, 1, 0, 1, 2, 0] := st [2, 1, 2, 1, 0, 1] [0, 2] [2, 0] [] B02
    _ = cs.wordProd [1, 2, 1, 1, 0, 1, 2, 0] := st [] [2, 1, 2] [1, 2, 1] [1, 0, 1, 2, 0] B12
    _ = cs.wordProd [1, 2, 0, 1, 2, 0] := st [1, 2] [1, 1] [] [0, 1, 2, 0] Rd1
    _ = cs.wordProd [1, 0, 2, 1, 2, 0] := st [1] [2, 0] [0, 2] [1, 2, 0] (B02).symm
    _ = cs.wordProd [1, 0, 1, 2, 1, 0] := st [1, 0] [2, 1, 2] [1, 2, 1] [0] B12

theorem c2_44 : cs.wordProd (2 :: nfs.getD 44 []) = cs.wordProd (nfs.getD (T 2 44) []) := by
  show cs.wordProd [2, 0, 1, 0, 1, 2, 1, 0, 1] = cs.wordProd [0, 1, 0, 1, 2, 1, 0, 1, 2]
  calc cs.wordProd [2, 0, 1, 0, 1, 2, 1, 0, 1] = cs.wordProd [0, 2, 1, 0, 1, 2, 1, 0, 1] := st [] [2, 0] [0, 2] [1, 0, 1, 2, 1, 0, 1] (B02).symm
    _ = cs.wordProd [0, 2, 1, 0, 2, 1, 2, 0, 1] := st [0, 2, 1, 0] [1, 2, 1] [2, 1, 2] [0, 1] (B12).symm
    _ = cs.wordProd [0, 2, 1, 2, 0, 1, 2, 0, 1] := st [0, 2, 1] [0, 2] [2, 0] [1, 2, 0, 1] B02
    _ = cs.wordProd [0, 2, 1, 2, 0, 1, 0, 2, 1] := st [0, 2, 1, 2, 0, 1] [2, 0] [0, 2] [1] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 0, 1, 0, 2, 1] := st [0] [2, 1, 2] [1, 2, 1] [0, 1, 0, 2, 1] B12
    _ = cs.wordProd [0, 1, 2, 0, 1, 0, 1, 2, 1] := st [0, 1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1] (B01).symm
    _ = cs.wordProd [0, 1, 0, 2, 1, 0, 1, 2, 1] := st [0, 1] [2, 0] [0, 2] [1, 0, 1, 2, 1] (B02).symm
    _ = cs.wordProd [0, 1, 0, 2, 1, 0, 2, 1, 2] := st [0, 1, 0, 2, 1, 0] [1, 2, 1] [2, 1, 2] [] (B12).symm
    _ = cs.wordProd [0, 1, 0, 2, 1, 2, 0, 1, 2] := st [0, 1, 0, 2, 1] [0, 2] [2, 0] [1, 2] B02
    _ = cs.wordProd [0, 1, 0, 1, 2, 1, 0, 1, 2] := st [0, 1, 0] [2, 1, 2] [1, 2, 1] [0, 1, 2] B12

theorem c2_45 : cs.wordProd (2 :: nfs.getD 45 []) = cs.wordProd (nfs.getD (T 2 45) []) := by
  show cs.wordProd [2, 0, 1, 0, 2, 1, 0, 1, 2] = cs.wordProd [0, 1, 0, 1, 2, 1, 0]
  calc cs.wordProd [2, 0, 1, 0, 2, 1, 0, 1, 2] = cs.wordProd [2, 0, 1, 2, 0, 1, 0, 1, 2] := st [2, 0, 1] [0, 2] [2, 0] [1, 0, 1, 2] B02
    _ = cs.wordProd [2, 0, 1, 2, 1, 0, 1, 0, 2] := st [2, 0, 1, 2] [0, 1, 0, 1] [1, 0, 1, 0] [2] B01
    _ = cs.wordProd [2, 0, 1, 2, 1, 0, 1, 2, 0] := st [2, 0, 1, 2, 1, 0, 1] [0, 2] [2, 0] [] B02
    _ = cs.wordProd [0, 2, 1, 2, 1, 0, 1, 2, 0] := st [] [2, 0] [0, 2] [1, 2, 1, 0, 1, 2, 0] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 1, 0, 1, 2, 0] := st [0] [2, 1, 2] [1, 2, 1] [1, 0, 1, 2, 0] B12
    _ = cs.wordProd [0, 1, 2, 0, 1, 2, 0] := st [0, 1, 2] [1, 1] [] [0, 1, 2, 0] Rd1
    _ = cs.wordProd [0, 1, 0, 2, 1, 2, 0] := st [0, 1] [2, 0] [0, 2] [1, 2, 0] (B02).symm
    _ = cs.wordProd [0, 1, 0, 1, 2, 1, 0] := st [0, 1, 0] [2, 1, 2] [1, 2, 1] [0] B12

theorem c2_46 : cs.wordProd (2 :: nfs.getD 46 []) = cs.wordProd (nfs.getD (T 2 46) []) := by
  show cs.wordProd [2, 1, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [1, 0, 1, 2, 1, 0, 1]
  calc cs.wordProd [2, 1, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [2, 1, 0, 2, 1, 2, 0, 1, 2] := st [2, 1, 0] [1, 2, 1] [2, 1, 2] [0, 1, 2] (B12).symm
    _ = cs.wordProd [2, 1, 2, 0, 1, 2, 0, 1, 2] := st [2, 1] [0, 2] [2, 0] [1, 2, 0, 1, 2] B02
    _ = cs.wordProd [2, 1, 2, 0, 1, 0, 2, 1, 2] := st [2, 1, 2, 0, 1] [2, 0] [0, 2] [1, 2] (B02).symm
    _ = cs.wordProd [1, 2, 1, 0, 1, 0, 2, 1, 2] := st [] [2, 1, 2] [1, 2, 1] [0, 1, 0, 2, 1, 2] B12
    _ = cs.wordProd [1, 2, 0, 1, 0, 1, 2, 1, 2] := st [1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 2] (B01).symm
    _ = cs.wordProd [1, 0, 2, 1, 0, 1, 2, 1, 2] := st [1] [2, 0] [0, 2] [1, 0, 1, 2, 1, 2] (B02).symm
    _ = cs.wordProd [1, 0, 2, 1, 0, 1, 1, 2, 1] := st [1, 0, 2, 1, 0, 1] [2, 1, 2] [1, 2, 1] [] B12
    _ = cs.wordProd [1, 0, 2, 1, 0, 2, 1] := st [1, 0, 2, 1, 0] [1, 1] [] [2, 1] Rd1
    _ = cs.wordProd [1, 0, 2, 1, 2, 0, 1] := st [1, 0, 2, 1] [0, 2] [2, 0] [1] B02
    _ = cs.wordProd [1, 0, 1, 2, 1, 0, 1] := st [1, 0] [2, 1, 2] [1, 2, 1] [0, 1] B12

theorem c2_47 : cs.wordProd (2 :: nfs.getD 47 []) = cs.wordProd (nfs.getD (T 2 47) []) := by
  show cs.wordProd [2, 0, 1, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [0, 1, 0, 1, 2, 1, 0, 1]
  calc cs.wordProd [2, 0, 1, 0, 1, 2, 1, 0, 1, 2] = cs.wordProd [0, 2, 1, 0, 1, 2, 1, 0, 1, 2] := st [] [2, 0] [0, 2] [1, 0, 1, 2, 1, 0, 1, 2] (B02).symm
    _ = cs.wordProd [0, 2, 1, 0, 2, 1, 2, 0, 1, 2] := st [0, 2, 1, 0] [1, 2, 1] [2, 1, 2] [0, 1, 2] (B12).symm
    _ = cs.wordProd [0, 2, 1, 2, 0, 1, 2, 0, 1, 2] := st [0, 2, 1] [0, 2] [2, 0] [1, 2, 0, 1, 2] B02
    _ = cs.wordProd [0, 2, 1, 2, 0, 1, 0, 2, 1, 2] := st [0, 2, 1, 2, 0, 1] [2, 0] [0, 2] [1, 2] (B02).symm
    _ = cs.wordProd [0, 1, 2, 1, 0, 1, 0, 2, 1, 2] := st [0] [2, 1, 2] [1, 2, 1] [0, 1, 0, 2, 1, 2] B12
    _ = cs.wordProd [0, 1, 2, 0, 1, 0, 1, 2, 1, 2] := st [0, 1, 2] [1, 0, 1, 0] [0, 1, 0, 1] [2, 1, 2] (B01).symm
    _ = cs.wordProd [0, 1, 0, 2, 1, 0, 1, 2, 1, 2] := st [0, 1] [2, 0] [0, 2] [1, 0, 1, 2, 1, 2] (B02).symm
    _ = cs.wordProd [0, 1, 0, 2, 1, 0, 1, 1, 2, 1] := st [0, 1, 0, 2, 1, 0, 1] [2, 1, 2] [1, 2, 1] [] B12
    _ = cs.wordProd [0, 1, 0, 2, 1, 0, 2, 1] := st [0, 1, 0, 2, 1, 0] [1, 1] [] [2, 1] Rd1
    _ = cs.wordProd [0, 1, 0, 2, 1, 2, 0, 1] := st [0, 1, 0, 2, 1] [0, 2] [2, 0] [1] B02
    _ = cs.wordProd [0, 1, 0, 1, 2, 1, 0, 1] := st [0, 1, 0] [2, 1, 2] [1, 2, 1] [0, 1] B12

theorem cl (i : Fin 3) (k : ℕ) (hk : k < 48) :
    cs.wordProd (i :: nfs.getD k []) = cs.wordProd (nfs.getD (T i k) []) := by
  fin_cases i <;> interval_cases k
  exacts [c0_0, c0_1, c0_2, c0_3, c0_4, c0_5, c0_6, c0_7, c0_8, c0_9, c0_10, c0_11, c0_12, c0_13, c0_14, c0_15, c0_16, c0_17, c0_18, c0_19, c0_20, c0_21, c0_22, c0_23, c0_24, c0_25, c0_26, c0_27, c0_28, c0_29, c0_30, c0_31, c0_32, c0_33, c0_34, c0_35, c0_36, c0_37, c0_38, c0_39, c0_40, c0_41, c0_42, c0_43, c0_44, c0_45, c0_46, c0_47, c1_0, c1_1, c1_2, c1_3, c1_4, c1_5, c1_6, c1_7, c1_8, c1_9, c1_10, c1_11, c1_12, c1_13, c1_14, c1_15, c1_16, c1_17, c1_18, c1_19, c1_20, c1_21, c1_22, c1_23, c1_24, c1_25, c1_26, c1_27, c1_28, c1_29, c1_30, c1_31, c1_32, c1_33, c1_34, c1_35, c1_36, c1_37, c1_38, c1_39, c1_40, c1_41, c1_42, c1_43, c1_44, c1_45, c1_46, c1_47, c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7, c2_8, c2_9, c2_10, c2_11, c2_12, c2_13, c2_14, c2_15, c2_16, c2_17, c2_18, c2_19, c2_20, c2_21, c2_22, c2_23, c2_24, c2_25, c2_26, c2_27, c2_28, c2_29, c2_30, c2_31, c2_32, c2_33, c2_34, c2_35, c2_36, c2_37, c2_38, c2_39, c2_40, c2_41, c2_42, c2_43, c2_44, c2_45, c2_46, c2_47]

theorem all_nf (w : MX.Group) : ∃ k < 48, w = cs.wordProd (nfs.getD k []) := by
  obtain ⟨l, rfl⟩ := cs.wordProd_surjective w
  induction l with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons i l ih =>
    obtain ⟨k, hk, h⟩ := ih
    exact ⟨T i k, Tlt i k hk, by rw [cs.wordProd_cons, h, ← cs.wordProd_cons, cl i k hk]⟩
theorem distinct : ∀ k < 48, ∀ k' < 48,
    ((nfs.getD k []).map gen).prod = ((nfs.getD k' []).map gen).prod → k = k' := by decide +kernel
theorem φ_inj : Function.Injective φ := by
  intro a b h
  obtain ⟨k, hk, rfl⟩ := all_nf a
  obtain ⟨k', hk', rfl⟩ := all_nf b
  rw [φ_word, φ_word] at h
  rw [distinct k hk k' hk' h]
theorem card_group : Nat.card MX.Group = 48 := by
  have hb : Function.Bijective (fun k : Fin 48 => cs.wordProd (nfs.getD k.val [])) := by
    refine ⟨fun a b h => ?_, fun w => ?_⟩
    · have h2 := congrArg φ h
      simp only [φ_word] at h2
      exact Fin.ext (distinct a.val a.isLt b.val b.isLt h2)
    · obtain ⟨k, hk, rfl⟩ := all_nf w
      exact ⟨⟨k, hk⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective _ hb, Nat.card_eq_fintype_card, Fintype.card_fin]
theorem MX_eq : MX = (CoxeterMatrix.B 3).reindex Fin.revPerm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- The signed permutations generated by `t₀, t₁, t₂` form a Coxeter system of type `B₃`
(Mathlib's `B₃` with the nodes numbered from the other end). -/
noncomputable def coxB3 : CoxeterSystem MX φ.range :=
  ⟨(MonoidHom.ofInjective φ_inj).symm⟩
theorem coxB3_simple (i : Fin 3) : (coxB3.simple i : Perm (Fin 6)) = gen i := by
  show ((MonoidHom.ofInjective φ_inj).symm.symm (MX.simple i) : Perm (Fin 6)) = gen i
  rw [MulEquiv.symm_symm, MonoidHom.ofInjective_apply]
  exact cs.lift_apply_simple liftable i
/-- The range of `φ` is the subgroup generated by `t₀, t₁, t₂`; it has 48 elements. -/
theorem range_eq : φ.range = Subgroup.closure (Set.range gen) := by
  rw [MonoidHom.range_eq_map, ← MX.subgroupClosure_range_simple, MonoidHom.map_closure,
    ← Set.range_comp]
  congr 1
theorem card_range : Nat.card φ.range = 48 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective φ_inj).toEquiv, card_group]
end B3Cox

#print axioms A3.q264_false_A3
#print axioms A3.q262_false_A3
#print axioms A3.q263_false_A3
#print axioms B3.all_four_B3
#print axioms B3.q263_false_B3
#print axioms A3.ell_spec
#print axioms B3.ell_spec
#print axioms B3.pal_iff
#print axioms A3Cox.coxA3_simple
#print axioms A3Cox.MX_eq
#print axioms B3Cox.coxB3_simple
#print axioms B3Cox.range_eq
#print axioms B3Cox.card_range
#print axioms B3Cox.MX_eq
#print axioms A3.fig22_edges
