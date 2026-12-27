import Mathlib

/-!
# Egge's Conjecture 6.10

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0.

E. S. Egge, *Restricted 3412-avoiding involutions: continued fractions, Chebyshev polynomials and
enumerations*, arXiv:math/0307050, Conjecture 6.10: for `l_1, …, l_m ≥ 1`, the generating
function `F_{[l_1,…,l_m]}(x) = Σ_n |I_n(3412, [l_1, …, l_m])| x^n` is symmetric in
`l_1, …, l_m`. Here `I_n(3412, π)` is the set of involutions of length `n` avoiding `3412` and
`π`, and `[l_1, …, l_m] = δ_{l_1} ⊕ ⋯ ⊕ δ_{l_m}` is the layered permutation.

The main theorem is `Egge.conjecture_6_10`: for every `n` and every rearrangement `L'` of `L`,
the two sets of involutions in `Equiv.Perm (Fin n)` have the same size. Pattern containment is
the usual one (`contains`), `p3412` is `3412` and `layered L` is `[l_1, …, l_m]` (0-based
values).

Proof outline (following the write-up, with a simplified middle part):
* `Fo`: plane forests of leaves and arcs; `cont F L` says that `F` has non-nested nodes, from
  left to right, of capacities `≥ l_1, …, l_m` (`cap leaf = 1`, `cap arc = 2 + max cap of
  children`).
* Proposition 2.8 (`w_surj`, `w_inj`, `avoid`): 3412-avoiding involutions are exactly the
  involutions `w F` of forests. Lemma 2 (`lemma2`, via chains in point sets): `w F` contains the
  layered permutation iff `cont F L`.
* `V L h`: generating function of lists of `h + 1` forests whose concatenation satisfies
  `cont · L`. Splitting the first forest at its first root of capacity `≥ l_1` gives two
  recurrences (`R1`, `R2`), hence `A_e f_{l::L} = c_l E_l f_L` (`Aop_f`) for the banded operator
  `A_e g (h) = (1 + e²) g(h) − e (g(h+1) + g(h−1))` with `e = x E_l` and `f(h) = x^h V(h)`.
  These operators commute (`Aop_comm`) and are injective (`Aop_inj`), so `f_L` is invariant
  under permutations of `L` (`f_perm`). No greedy scan, paths or infinite matrices are needed.
-/

section EG1

/-! Forests of leaves and arcs, capacities, and containment of layer sequences. -/

namespace Egge

/-- Plane forests: `leaf r` is a leaf followed by the forest `r`; `arc c r` is an arc with
child forest `c`, followed by `r`. -/
inductive Fo
  | nil
  | leaf (r : Fo)
  | arc (c r : Fo)
  deriving DecidableEq

namespace Fo

def size : Fo → ℕ
  | nil => 0
  | leaf r => r.size + 1
  | arc c r => c.size + r.size + 2

/-- Largest capacity of a root (`cap leaf = 1`, `cap (arc c) = 2 + mc c`). -/
def mc : Fo → ℕ
  | nil => 0
  | leaf r => max 1 r.mc
  | arc c r => max (c.mc + 2) r.mc

def app : Fo → Fo → Fo
  | nil, Y => Y
  | leaf r, Y => leaf (r.app Y)
  | arc c r, Y => arc c (r.app Y)

/-- `F.cont L`: the forest has nodes `u_1, …, u_m`, pairwise non-nested and from left to right,
with `cap u_i ≥ L_i`. -/
def cont : Fo → List ℕ → Prop
  | nil, L => L = []
  | leaf r, L => r.cont L ∨ ∃ l L', L = l :: L' ∧ l ≤ 1 ∧ r.cont L'
  | arc c r, L => (∃ L1 L2, L = L1 ++ L2 ∧ c.cont L1 ∧ r.cont L2) ∨
      ∃ l L', L = l :: L' ∧ l ≤ c.mc + 2 ∧ r.cont L'

@[simp] lemma size_app (X Y : Fo) : (X.app Y).size = X.size + Y.size := by
  induction X with
  | nil => simp [app, size]
  | leaf r ih => simp [app, size, ih]; omega
  | arc c r _ ih => simp [app, size, ih]; omega

lemma mc_app (X Y : Fo) : (X.app Y).mc = max X.mc Y.mc := by
  induction X with
  | nil => simp [app, mc]
  | leaf r ih => simp [app, mc, ih, max_assoc]
  | arc c r _ ih => simp [app, mc, ih, max_assoc]

@[simp] lemma app_nil (X : Fo) : X.app nil = X := by
  induction X with
  | nil => rfl
  | leaf r ih => simp [app, ih]
  | arc c r _ ih => simp [app, ih]

lemma app_assoc (X Y Z : Fo) : (X.app Y).app Z = X.app (Y.app Z) := by
  induction X with
  | nil => rfl
  | leaf r ih => simp [app, ih]
  | arc c r _ ih => simp [app, ih]

lemma cont_nil_right (F : Fo) : F.cont [] := by
  induction F with
  | nil => rfl
  | leaf r ih => exact Or.inl ih
  | arc c r ihc ihr => exact Or.inl ⟨[], [], rfl, ihc, ihr⟩

lemma le_mc_of_cont {F : Fo} {l : ℕ} {L : List ℕ} (h : F.cont (l :: L)) : l ≤ F.mc := by
  induction F generalizing l L with
  | nil => simp [cont] at h
  | leaf r ih =>
    simp only [cont, mc] at h ⊢
    rcases h with h | ⟨l', L', he, hl, -⟩
    · exact le_max_of_le_right (ih h)
    · simp at he; omega
  | arc c r ihc ihr =>
    simp only [cont, mc] at h ⊢
    rcases h with ⟨L1, L2, he, h1, h2⟩ | ⟨l', L', he, hl, -⟩
    · rcases L1 with _ | ⟨a, L1⟩
      · simp at he; subst he; exact le_max_of_le_right (ihr h2)
      · simp at he; obtain ⟨rfl, -⟩ := he; have := ihc h1; omega
    · simp at he; omega

lemma cont_tail {F : Fo} {l : ℕ} {L : List ℕ} (h : F.cont (l :: L)) : F.cont L := by
  induction F generalizing l L with
  | nil => simp [cont] at h
  | leaf r ih =>
    simp only [cont] at h ⊢
    rcases h with h | ⟨l', L', he, hl, h⟩
    · exact Or.inl (ih h)
    · simp at he; obtain ⟨-, rfl⟩ := he; exact Or.inl h
  | arc c r ihc ihr =>
    simp only [cont] at h ⊢
    rcases h with ⟨L1, L2, he, h1, h2⟩ | ⟨l', L', he, hl, h⟩
    · rcases L1 with _ | ⟨a, L1⟩
      · simp at he; subst he; exact Or.inl ⟨[], L, rfl, cont_nil_right c, ihr h2⟩
      · simp at he; obtain ⟨rfl, rfl⟩ := he; exact Or.inl ⟨L1, L2, rfl, ihc h1, h2⟩
    · simp at he; obtain ⟨-, rfl⟩ := he; exact Or.inl ⟨[], _, rfl, cont_nil_right c, h⟩

lemma cont_single {F : Fo} {l : ℕ} (h1 : 1 ≤ l) (h : l ≤ F.mc) : F.cont [l] := by
  induction F with
  | nil => simp [mc] at h; omega
  | leaf r ih =>
    simp only [cont, mc] at h ⊢
    by_cases hl : l ≤ 1
    · exact Or.inr ⟨l, [], rfl, hl, cont_nil_right r⟩
    · exact Or.inl (ih (by omega))
  | arc c r _ ihr =>
    simp only [cont, mc] at h ⊢
    by_cases hl : l ≤ c.mc + 2
    · exact Or.inr ⟨l, [], rfl, hl, cont_nil_right r⟩
    · exact Or.inl ⟨[], [l], rfl, cont_nil_right c, ihr (by omega)⟩

lemma cont_app (X Y : Fo) (L : List ℕ) :
    (X.app Y).cont L ↔ ∃ L1 L2, L = L1 ++ L2 ∧ X.cont L1 ∧ Y.cont L2 := by
  induction X generalizing L with
  | nil =>
    simp only [app, cont]
    constructor
    · intro h; exact ⟨[], L, rfl, rfl, h⟩
    · rintro ⟨L1, L2, rfl, rfl, h⟩; simpa using h
  | leaf r ih =>
    simp only [app, cont]
    constructor
    · rintro (h | ⟨l, L', rfl, hl, h⟩)
      · obtain ⟨L1, L2, rfl, h1, h2⟩ := (ih L).1 h
        exact ⟨L1, L2, rfl, Or.inl h1, h2⟩
      · obtain ⟨L1, L2, rfl, h1, h2⟩ := (ih L').1 h
        exact ⟨l :: L1, L2, rfl, Or.inr ⟨l, L1, rfl, hl, h1⟩, h2⟩
    · rintro ⟨L1, L2, rfl, h1 | ⟨l, L1', rfl, hl, h1⟩, h2⟩
      · exact Or.inl ((ih _).2 ⟨L1, L2, rfl, h1, h2⟩)
      · exact Or.inr ⟨l, L1' ++ L2, rfl, hl, (ih _).2 ⟨L1', L2, rfl, h1, h2⟩⟩
  | arc c r _ ih =>
    simp only [app, cont]
    constructor
    · rintro (⟨L1, L2, rfl, h1, h2⟩ | ⟨l, L', rfl, hl, h⟩)
      · obtain ⟨M1, M2, rfl, g1, g2⟩ := (ih L2).1 h2
        exact ⟨L1 ++ M1, M2, by simp, Or.inl ⟨L1, M1, rfl, h1, g1⟩, g2⟩
      · obtain ⟨M1, M2, rfl, g1, g2⟩ := (ih L').1 h
        exact ⟨l :: M1, M2, rfl, Or.inr ⟨l, M1, rfl, hl, g1⟩, g2⟩
    · rintro ⟨L1, L2, rfl, ⟨M1, M2, rfl, g1, g2⟩ | ⟨l, L1', rfl, hl, g⟩, h2⟩
      · exact Or.inl ⟨M1, M2 ++ L2, by simp, g1, (ih _).2 ⟨M2, L2, rfl, g2, h2⟩⟩
      · exact Or.inr ⟨l, L1' ++ L2, rfl, hl, (ih _).2 ⟨L1', L2, rfl, g, h2⟩⟩

/-- A node: `none` is a leaf, `some c` an arc with child forest `c`. -/
def node : Option Fo → Fo → Fo
  | none, F => leaf F
  | some c, F => arc c F

def cap : Option Fo → ℕ
  | none => 1
  | some c => c.mc + 2

def nsize : Option Fo → ℕ
  | none => 1
  | some c => c.size + 2

@[simp] lemma size_node (R : Option Fo) (F : Fo) : (node R F).size = nsize R + F.size := by
  cases R <;> simp [node, nsize, size] <;> omega

lemma mc_node (R : Option Fo) (F : Fo) : (node R F).mc = max (cap R) F.mc := by
  cases R <;> simp [node, cap, mc]

/-- (C1) A prefix with all capacities below `l` contributes nothing. -/
lemma cont_pre {B X : Fo} {l : ℕ} {L : List ℕ} (hB : B.mc < l) :
    (B.app X).cont (l :: L) ↔ X.cont (l :: L) := by
  rw [cont_app]
  constructor
  · rintro ⟨L1, L2, he, h1, h2⟩
    rcases L1 with _ | ⟨a, L1⟩
    · simpa using he ▸ h2
    · simp at he; obtain ⟨rfl, -⟩ := he; exact absurd (le_mc_of_cont h1) (by omega)
  · intro h; exact ⟨[], _, rfl, cont_nil_right B, h⟩

/-- (C2) The first node of capacity `≥ l` whose children have capacities `< l` is `u_1`. -/
lemma cont_complete {B X : Fo} {R : Option Fo} {l : ℕ} {L : List ℕ} (hB : B.mc < l)
    (hR : l ≤ cap R) (hc : ∀ c, R = some c → c.mc < l) :
    (B.app (node R X)).cont (l :: L) ↔ X.cont L := by
  rw [cont_pre hB]
  cases R with
  | none =>
    simp only [node, cont, cap] at hR ⊢
    constructor
    · rintro (h | ⟨l', L', he, -, h⟩)
      · exact cont_tail h
      · simp at he; obtain ⟨-, rfl⟩ := he; exact h
    · intro h; exact Or.inr ⟨l, L, rfl, hR, h⟩
  | some c =>
    have hc' := hc c rfl
    simp only [node, cont, cap] at hR ⊢
    constructor
    · rintro (⟨L1, L2, he, h1, h2⟩ | ⟨l', L', he, -, h⟩)
      · rcases L1 with _ | ⟨a, L1⟩
        · simp at he; subst he; exact cont_tail h2
        · simp at he; obtain ⟨rfl, -⟩ := he; exact absurd (le_mc_of_cont h1) (by omega)
      · simp at he; obtain ⟨-, rfl⟩ := he; exact h
    · intro h; exact Or.inr ⟨l, L, rfl, hR, h⟩

/-- (C3) An arc whose children already reach capacity `l` can be opened up. -/
lemma cont_open {B c X : Fo} {l : ℕ} {L : List ℕ} (hl : 1 ≤ l) (hB : B.mc < l) (hc : l ≤ c.mc) :
    (B.app (arc c X)).cont (l :: L) ↔ (c.app X).cont (l :: L) := by
  rw [cont_pre hB, cont_app]
  simp only [cont]
  constructor
  · rintro (h | ⟨l', L', he, -, h⟩)
    · exact h
    · simp at he; obtain ⟨rfl, rfl⟩ := he
      exact ⟨[_], _, rfl, cont_single hl hc, h⟩
  · intro h; exact Or.inl h

end Fo
end Egge

end EG1

section EG2
open Finset PowerSeries

/-! Generating functions of forests and lists of forests, and the two recurrences. -/

namespace Egge
open Fo

/-- A combinatorial class: a weight with finite fibres. -/
structure Cls (α : Type) where
  wt : α → ℕ
  en : ℕ → Finset α
  mem : ∀ a n, a ∈ en n ↔ wt a = n

open Classical in
noncomputable def gf {α : Type} (C : Cls α) (P : α → Prop) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (((C.en n).filter P).card : ℤ)

open Classical in
noncomputable def Cls.prod {α β : Type} (C : Cls α) (D : Cls β) : Cls (α × β) where
  wt x := C.wt x.1 + D.wt x.2
  en n := (antidiagonal n).biUnion fun p => C.en p.1 ×ˢ D.en p.2
  mem x n := by
    simp only [mem_biUnion, HasAntidiagonal.mem_antidiagonal, mem_product, C.mem, D.mem]
    constructor
    · rintro ⟨p, hp, h1, h2⟩; omega
    · intro h; exact ⟨(C.wt x.1, D.wt x.2), by simpa using h, rfl, rfl⟩

open Classical in
noncomputable def Cls.ofSup {α : Type} (wt : α → ℕ) (sup : ℕ → Finset α)
    (h : ∀ a, a ∈ sup (wt a)) : Cls α where
  wt := wt
  en n := (sup n).filter fun a => wt a = n
  mem a n := by
    simp only [mem_filter]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨h a, rfl⟩

lemma gf_iff {α : Type} (C : Cls α) {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) : gf C P = gf C Q := by
  have : P = Q := funext fun a => propext (h a)
  subst this; rfl

lemma gf_split {α : Type} (C : Cls α) (P R : α → Prop) :
    gf C P = gf C (fun a => P a ∧ R a) + gf C (fun a => P a ∧ ¬ R a) := by
  classical
  ext n
  simp only [gf, coeff_mk, map_add]
  rw [← Nat.cast_add, card_filter, card_filter, card_filter, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases hP : P a <;> by_cases hR : R a <;> simp [hP, hR]

lemma gf_prod {α β : Type} (C : Cls α) (D : Cls β) (P : α → Prop) (Q : β → Prop) :
    gf (C.prod D) (fun x => P x.1 ∧ Q x.2) = gf C P * gf D Q := by
  classical
  ext n
  rw [coeff_mul]
  simp only [gf, coeff_mk, Cls.prod]
  rw [filter_biUnion, card_biUnion]
  · push_cast
    refine sum_congr rfl fun p _ => ?_
    rw [card_filter, card_filter, card_filter, sum_product]
    push_cast
    rw [sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases hP : P a <;> by_cases hQ : Q b <;> simp [hP, hQ]
  · intro p _ q _ hpq
    simp only [Function.onFun]
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_filter, mem_product, C.mem, D.mem] at hx hx'
    exact hpq (Prod.ext (hx.1.1.symm.trans hx'.1.1) (hx.1.2.symm.trans hx'.1.2))

lemma gf_bij {α β : Type} (C : Cls α) (D : Cls β) (P : α → Prop) (Q : β → Prop) (i : α → β)
    (hi : ∀ a, P a → Q (i a) ∧ D.wt (i a) = C.wt a)
    (inj : ∀ a b, P a → P b → i a = i b → a = b)
    (surj : ∀ b, Q b → ∃ a, P a ∧ i a = b) : gf C P = gf D Q := by
  classical
  ext n
  simp only [gf, coeff_mk]
  congr 1
  refine card_bij (fun a _ => i a) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, C.mem, D.mem] at ha ⊢
    exact ⟨(hi a ha.2).2.trans ha.1, (hi a ha.2).1⟩
  · intro a ha b hb h
    simp only [mem_filter] at ha hb
    exact inj a b ha.2 hb.2 h
  · intro b hb
    simp only [mem_filter, C.mem, D.mem] at hb
    obtain ⟨a, ha, rfl⟩ := surj b hb.2
    exact ⟨a, by simp only [mem_filter, C.mem]; exact ⟨((hi a ha).2.symm.trans hb.1), ha⟩, rfl⟩

/-- The one-element class of weight `w`. -/
def unitC (w : ℕ) : Cls Unit where
  wt _ := w
  en n := if n = w then {()} else ∅
  mem a n := by by_cases h : n = w <;> simp [h] <;> omega

lemma gf_unit (w : ℕ) : gf (unitC w) (fun _ => True) = X ^ w := by
  classical
  ext n
  simp only [gf, coeff_mk, coeff_X_pow, unitC]
  split_ifs <;> simp

/-- Forests with at most `k` nodes in every chain (enough to contain all forests of size `≤ k`). -/
def G : ℕ → Finset Fo
  | 0 => {nil}
  | k + 1 => insert nil ((G k).image leaf ∪ ((G k) ×ˢ (G k)).image fun p => arc p.1 p.2)

lemma mem_G {F : Fo} {k : ℕ} (h : F.size ≤ k) : F ∈ G k := by
  induction F generalizing k with
  | nil => cases k <;> simp [G]
  | leaf r ih =>
    simp only [size] at h
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [G, mem_insert, mem_union, mem_image]
    exact Or.inr (Or.inl ⟨r, ih (by omega), rfl⟩)
  | arc c r ihc ihr =>
    simp only [size] at h
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [G, mem_insert, mem_union, mem_image, mem_product]
    exact Or.inr (Or.inr ⟨(c, r), ⟨ihc (by omega), ihr (by omega)⟩, rfl⟩)

noncomputable def FoC : Cls Fo := Cls.ofSup size G (fun F => mem_G le_rfl)

noncomputable def NodeC : Cls (Option Fo) :=
  Cls.ofSup nsize (fun n => insert none ((G n).image some))
    (fun R => by cases R <;> simp [nsize]; exact mem_G (by omega))

/-- Lists of `k` forests. -/
def T : ℕ → Type
  | 0 => Unit
  | k + 1 => Fo × T k

noncomputable def TC : (k : ℕ) → Cls (T k)
  | 0 => unitC 0
  | k + 1 => FoC.prod (TC k)

/-- Concatenation of a list of forests. -/
def cat : (k : ℕ) → T k → Fo
  | 0, _ => nil
  | k + 1, t => t.1.app (cat k t.2)

/-- Lists of `h + 1` forests whose concatenation contains `L`. -/
noncomputable def V (L : List ℕ) (h : ℕ) : PowerSeries ℤ :=
  gf (TC (h + 1)) (fun t => (cat (h + 1) t).cont L)

/-- Those whose first forest has a root of capacity `≥ l`. -/
noncomputable def U (l : ℕ) (L : List ℕ) (h : ℕ) : PowerSeries ℤ :=
  gf (TC (h + 1)) (fun t : Fo × T h => l ≤ t.1.mc ∧ (cat (h + 1) t).cont (l :: L))

/-- `E_l`: forests all of whose capacities are `< l`. -/
noncomputable def Ec (l : ℕ) : PowerSeries ℤ := gf FoC (fun F => F.mc < l)

/-- `c_l`: nodes of capacity `≥ l` whose child forest is in `E_l`. -/
noncomputable def cc (l : ℕ) : PowerSeries ℤ :=
  gf NodeC (fun R => l ≤ cap R ∧ ∀ c, R = some c → c.mc < l)

lemma R1 (l : ℕ) (L : List ℕ) (h : ℕ) :
    V (l :: L) (h + 1) = Ec l * V (l :: L) h + U l L (h + 1) := by
  unfold V U Ec
  change gf (FoC.prod (TC (h + 1))) (fun t => (t.1.app (cat (h + 1) t.2)).cont (l :: L)) = _
  rw [gf_split _ _ (fun t => t.1.mc < l)]
  congr 1
  · rw [← gf_prod]
    exact gf_iff _ fun t => ⟨fun ⟨h1, h2⟩ => ⟨h2, (cont_pre h2).1 h1⟩,
      fun ⟨h1, h2⟩ => ⟨(cont_pre h1).2 h2, h1⟩⟩
  · exact gf_iff _ fun t => ⟨fun ⟨h1, h2⟩ => ⟨not_lt.1 h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, not_lt.2 h1⟩⟩

lemma R1_zero (l : ℕ) (L : List ℕ) : V (l :: L) 0 = U l L 0 := by
  unfold V U
  refine gf_iff _ fun t => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have : cat 1 t = t.1 := by simp [cat]
  rw [this] at h
  exact le_mc_of_cont h

/-- The decomposition `F = B ++ R :: F''` at the first root of capacity `≥ l`. -/
lemma decomp_inj {l : ℕ} {B B' F F' : Fo} {R R' : Option Fo} (hB : B.mc < l) (hR : l ≤ cap R)
    (hB' : B'.mc < l) (hR' : l ≤ cap R') (h : B.app (node R F) = B'.app (node R' F')) :
    B = B' ∧ R = R' ∧ F = F' := by
  induction B generalizing B' with
  | nil =>
    cases B' with
    | nil => cases R <;> cases R' <;> simp_all [node, app]
    | leaf r' =>
      cases R with
      | none => simp only [mc] at hB'; simp only [cap] at hR; omega
      | some c => simp [node, app] at h
    | arc c' r' =>
      cases R with
      | none => simp [node, app] at h
      | some c =>
        simp only [node, app, arc.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp only [mc] at hB'; simp only [cap] at hR; omega
  | leaf r ih =>
    cases B' with
    | nil => clear ih; cases R <;> cases R' <;> simp_all [node, app, cap, mc] <;> omega
    | leaf r' =>
      simp only [app, leaf.injEq] at h
      simp only [mc] at hB hB'
      obtain ⟨h1, h2, h3⟩ := ih (by omega) (B' := r') (by omega) h
      exact ⟨by rw [h1], h2, h3⟩
    | arc c' r' => simp [app] at h
  | arc c r _ ih =>
    cases B' with
    | nil =>
      clear ih
      cases R' with
      | none => simp [node, app] at h
      | some c' =>
        simp only [node, app, arc.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp only [mc] at hB; simp only [cap] at hR'; omega
    | leaf r' => simp [app] at h
    | arc c' r' =>
      simp only [app, arc.injEq] at h
      simp only [mc] at hB hB'
      obtain ⟨h1, h2, h3⟩ := ih (by omega) (B' := r') (by omega) h.2
      exact ⟨by rw [h.1, h1], h2, h3⟩

lemma decomp_surj {l : ℕ} (hl : 1 ≤ l) {F : Fo} (h : l ≤ F.mc) :
    ∃ (B : Fo) (R : Option Fo) (F' : Fo), B.mc < l ∧ l ≤ cap R ∧ B.app (node R F') = F := by
  induction F with
  | nil => simp [mc] at h; omega
  | leaf r ih =>
    by_cases h1 : l ≤ 1
    · exact ⟨nil, none, r, by simp [mc]; omega, by simp [cap]; omega, rfl⟩
    · simp only [mc] at h
      obtain ⟨B, R, F', h2, h3, rfl⟩ := ih (by omega)
      exact ⟨leaf B, R, F', by simp [mc]; omega, h3, rfl⟩
  | arc c r _ ihr =>
    by_cases h1 : l ≤ c.mc + 2
    · exact ⟨nil, some c, r, by simp [mc]; omega, by simp [cap]; omega, rfl⟩
    · simp only [mc] at h
      obtain ⟨B, R, F', h2, h3, rfl⟩ := ihr (by omega)
      exact ⟨arc c B, R, F', by simp [mc]; omega, h3, rfl⟩

lemma node_app (R : Option Fo) (F Z : Fo) : (node R F).app Z = node R (F.app Z) := by
  cases R <;> rfl

lemma R2 (l : ℕ) (hl : 1 ≤ l) (L : List ℕ) (h : ℕ) :
    U l L h = cc l * Ec l * V L h + X ^ 2 * Ec l * U l L (h + 1) := by
  -- step (a): decompose the first forest
  have hA : U l L h = gf ((FoC.prod (NodeC.prod FoC)).prod (TC h))
      (fun x => x.1.1.mc < l ∧ l ≤ cap x.1.2.1 ∧
        (x.1.1.app (node x.1.2.1 (x.1.2.2.app (cat h x.2)))).cont (l :: L)) := by
    unfold U
    symm
    refine gf_bij _ (TC (h + 1)) _ _ (fun x => ((x.1.1.app (node x.1.2.1 x.1.2.2)), x.2))
      ?_ ?_ ?_
    · rintro ⟨⟨B, R, F⟩, t⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [mc_app, mc_node]; omega
      · change ((B.app (node R F)).app (cat h t)).cont (l :: L)
        rwa [app_assoc, node_app]
      · simp [TC, Cls.prod, FoC, NodeC, Cls.ofSup]; try omega
    · rintro ⟨⟨B, R, F⟩, t⟩ ⟨⟨B', R', F'⟩, t'⟩ ⟨h1, h2, -⟩ ⟨h1', h2', -⟩ he
      dsimp only at h1 h2 h1' h2' he
      obtain ⟨he1, he2⟩ := Prod.mk.inj he
      obtain ⟨e1, e2, e3⟩ := decomp_inj h1 h2 h1' h2' he1
      subst e1 e2 e3 he2; rfl
    · rintro ⟨F0, t⟩ ⟨h1, h2⟩
      obtain ⟨B, R, F', g1, g2, rfl⟩ := decomp_surj hl h1
      refine ⟨⟨⟨B, R, F'⟩, t⟩, ⟨g1, g2, ?_⟩, rfl⟩
      change ((B.app (node R F')).app (cat h t)).cont (l :: L) at h2
      rwa [app_assoc, node_app] at h2
  rw [hA, gf_split _ _ (fun x => ∀ c, x.1.2.1 = some c → c.mc < l)]
  congr 1
  · -- completing node
    rw [show cc l * Ec l * V L h = gf (FoC.prod (NodeC.prod (TC (h + 1))))
        (fun x => x.1.mc < l ∧ ((l ≤ cap x.2.1 ∧ ∀ c, x.2.1 = some c → c.mc < l) ∧
          (cat (h + 1) x.2.2).cont L)) from by
      have e1 := gf_prod FoC (NodeC.prod (TC (h + 1))) (fun F => F.mc < l)
        (fun y => (l ≤ cap y.1 ∧ ∀ c, y.1 = some c → c.mc < l) ∧ (cat (h + 1) y.2).cont L)
      have e2 := gf_prod NodeC (TC (h + 1)) (fun R => l ≤ cap R ∧ ∀ c, R = some c → c.mc < l)
        (fun t => (cat (h + 1) t).cont L)
      beta_reduce at e1 e2
      rw [e1, e2]; unfold Ec cc V; ring]
    refine gf_bij _ _ _ _ (fun x => (x.1.1, (x.1.2.1, (x.1.2.2, x.2)))) ?_ ?_ ?_
    · rintro ⟨⟨B, R, F⟩, t⟩ ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨⟨h1, ⟨h2, h4⟩, ?_⟩, ?_⟩
      · exact (cont_complete h1 h2 h4).1 h3
      · simp [TC, Cls.prod, FoC, NodeC, Cls.ofSup]; try omega
    · rintro ⟨⟨B, R, F⟩, t⟩ ⟨⟨B', R', F'⟩, t'⟩ - - he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he; rfl
    · rintro ⟨B, R, F, t⟩ ⟨h1, ⟨h2, h4⟩, h3⟩
      exact ⟨⟨⟨B, R, F⟩, t⟩, ⟨⟨h1, h2, (cont_complete h1 h2 h4).2 h3⟩, h4⟩, rfl⟩
  · -- an arc whose children reach capacity `l`
    rw [show X ^ 2 * Ec l * U l L (h + 1) = gf (FoC.prod ((unitC 2).prod (TC (h + 2))))
        (fun x => x.1.mc < l ∧ (True ∧ (l ≤ (Prod.fst (β := T (h + 1)) x.2.2).mc ∧
          (cat (h + 2) x.2.2).cont (l :: L)))) from by
      have e1 := gf_prod FoC ((unitC 2).prod (TC (h + 2))) (fun F => F.mc < l)
        (fun y => True ∧ (l ≤ (Prod.fst (β := T (h + 1)) y.2).mc ∧ (cat (h + 2) y.2).cont (l :: L)))
      have e2 := gf_prod (unitC 2) (TC (h + 2)) (fun _ => True)
        (fun t => l ≤ (Prod.fst (β := T (h + 1)) t).mc ∧ (cat (h + 2) t).cont (l :: L))
      beta_reduce at e1 e2
      rw [e1, e2, gf_unit]; unfold Ec U; rw [← mul_assoc, mul_comm (gf FoC _) (X ^ 2)]; rfl]
    refine gf_bij _ _ _ _ (fun x => (x.1.1, ((), ((x.1.2.1.getD nil), (x.1.2.2, x.2))))) ?_ ?_ ?_
    · rintro ⟨⟨B, R, F⟩, t⟩ ⟨⟨h1, h2, h3⟩, h4⟩
      cases R with
      | none => exact absurd (fun c hc => by simp at hc) h4
      | some c =>
        have hc : l ≤ c.mc := by
          by_contra hn; exact h4 (fun c' hc' => by simp at hc'; subst hc'; omega)
        refine ⟨⟨h1, trivial, hc, ?_⟩, ?_⟩
        · change (c.app ((F.app (cat h t)))).cont (l :: L)
          exact (cont_open hl h1 hc).1 h3
        · simp [TC, Cls.prod, FoC, NodeC, Cls.ofSup, unitC, nsize]; try omega
    · rintro ⟨⟨B, R, F⟩, t⟩ ⟨⟨B', R', F'⟩, t'⟩ ⟨-, h4⟩ ⟨-, h4'⟩ he
      cases R with
      | none => exact absurd (fun c hc => by simp at hc) h4
      | some c =>
        cases R' with
        | none => exact absurd (fun c hc => by simp at hc) h4'
        | some c' =>
          simp only [Option.getD_some, Prod.mk.injEq] at he
          obtain ⟨rfl, -, rfl, rfl, rfl⟩ := he; rfl
    · rintro ⟨B, u, c, F, t⟩ ⟨h1, -, hc, h3⟩
      dsimp only at h1 hc h3
      refine ⟨⟨⟨B, some c, F⟩, t⟩, ⟨⟨h1, by simp [cap]; omega, ?_⟩,
        fun h4 => by have := h4 c rfl; omega⟩, rfl⟩
      exact (cont_open hl h1 hc).2 h3

end Egge

end EG2

section EG3
open PowerSeries

/-! The banded operators `A_e`, their commutation and injectivity, and the symmetry. -/

namespace Egge

/-- `g(h - 1)`, with `g(-1) = 0`. -/
def pv (g : ℕ → PowerSeries ℤ) : ℕ → PowerSeries ℤ
  | 0 => 0
  | k + 1 => g k

/-- `(A_e g)(h) = (1 + e²) g(h) − e (g(h+1) + g(h−1))`. -/
noncomputable def Aop (e : PowerSeries ℤ) (g : ℕ → PowerSeries ℤ) (h : ℕ) : PowerSeries ℤ :=
  (1 + e ^ 2) * g h - e * g (h + 1) - e * pv g h

lemma Aop_comm (e e' : PowerSeries ℤ) (g : ℕ → PowerSeries ℤ) :
    Aop e (Aop e' g) = Aop e' (Aop e g) := by
  funext h
  rcases h with _ | _ | k
  · simp only [Aop, pv]; ring
  · simp only [Aop, pv]; ring
  · simp only [Aop, pv]; ring

lemma Aop_sub (e : PowerSeries ℤ) (g g' : ℕ → PowerSeries ℤ) :
    Aop e (g - g') = Aop e g - Aop e g' := by
  funext h; rcases h with _ | k <;> simp only [Aop, pv, Pi.sub_apply] <;> ring

lemma Aop_smul (e c : PowerSeries ℤ) (g : ℕ → PowerSeries ℤ) :
    Aop e (fun h => c * g h) = fun h => c * Aop e g h := by
  funext h; rcases h with _ | k <;> simp only [Aop, pv] <;> ring

lemma coeff_mul_eq_zero {e y : PowerSeries ℤ} (he : constantCoeff e = 0) {n : ℕ}
    (hy : ∀ m < n, coeff m y = 0) : coeff n (e * y) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rcases Nat.eq_zero_or_pos p.1 with h0 | h0
  · rw [h0, coeff_zero_eq_constantCoeff_apply, he, zero_mul]
  · rw [hy p.2 (by omega), mul_zero]

lemma Aop_inj {e : PowerSeries ℤ} (he : constantCoeff e = 0) {g : ℕ → PowerSeries ℤ}
    (h0 : Aop e g = 0) : g = 0 := by
  have key : ∀ n, ∀ h, coeff n (g h) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h
      have hA := congrFun h0 h
      simp only [Aop, Pi.zero_apply] at hA
      have hg : g h = e * (g (h + 1) + pv g h - e * g h) := by linear_combination hA
      rw [hg]
      refine coeff_mul_eq_zero he fun m hm => ?_
      rw [map_sub, map_add, coeff_mul_eq_zero he (fun k hk => ih k (by omega) h), ih m hm]
      rcases h with _ | k
      · simp [pv]
      · simp [pv, ih m hm k]
  funext h; ext n; simp [key n h]

/-- `f_L(h) = x^h V_L(h)`. -/
noncomputable def f (L : List ℕ) (h : ℕ) : PowerSeries ℤ := X ^ h * V L h

noncomputable def ee (l : ℕ) : PowerSeries ℤ := X * Ec l

lemma ee_const (l : ℕ) : constantCoeff (ee l) = 0 := by simp [ee]

/-- The recurrence `A_{e_l} f_{l::L} = c_l E_l f_L`. -/
lemma Aop_f (l : ℕ) (hl : 1 ≤ l) (L : List ℕ) :
    Aop (ee l) (f (l :: L)) = fun h => cc l * Ec l * f L h := by
  funext h
  let u : ℕ → PowerSeries ℤ := fun h => X ^ h * U l L h
  have hu : ∀ h, u h = f (l :: L) h - ee l * pv (f (l :: L)) h := by
    intro h
    rcases h with _ | k
    · simp [u, f, pv, R1_zero]
    · simp only [u, f, pv, ee, R1]; ring
  have hu2 : ∀ h, u h - ee l * u (h + 1) = cc l * Ec l * f L h := by
    intro h
    simp only [u, f, ee]
    rw [R2 l hl L h]; ring
  rw [← hu2, hu, hu]
  simp only [Aop, pv]; ring

theorem f_perm {L1 L2 : List ℕ} (hp : L1.Perm L2) (hpos : ∀ l ∈ L1, 1 ≤ l) :
    f L1 = f L2 := by
  induction hp with
  | nil => rfl
  | @cons x A B p ih =>
    have hx := hpos x (by simp)
    have h1 := ih (fun l hl => hpos l (by simp [hl]))
    have : Aop (ee x) (f (x :: A) - f (x :: B)) = 0 := by
      rw [Aop_sub, Aop_f x hx, Aop_f x hx, h1]; simp
    exact sub_eq_zero.1 (Aop_inj (ee_const x) this)
  | swap x y l =>
    have hx := hpos x (by simp)
    have hy := hpos y (by simp)
    have h2 : Aop (ee x) (Aop (ee y) (f (y :: x :: l) - f (x :: y :: l))) = 0 := by
      rw [Aop_sub, Aop_sub, Aop_f y hy, Aop_smul, Aop_f x hx, Aop_comm (ee x) (ee y),
        Aop_f x hx, Aop_smul, Aop_f y hy]
      funext h; simp only [Pi.sub_apply, Pi.zero_apply]; ring
    exact sub_eq_zero.1 (Aop_inj (ee_const y) (Aop_inj (ee_const x) h2))
  | trans p1 p2 ih1 ih2 =>
    rw [ih1 hpos, ih2 (fun l hl => hpos l (p1.mem_iff.2 hl))]

/-- Forests of size `n` containing `L` and containing any rearrangement of `L` are equinumerous. -/
theorem V0_perm {L1 L2 : List ℕ} (hp : L1.Perm L2) (hpos : ∀ l ∈ L1, 1 ≤ l) :
    V L1 0 = V L2 0 := by
  have := congrFun (f_perm hp hpos) 0
  simpa [f] using this

end Egge

end EG3

section EG4

/-! 3412-avoiding involutions are the permutations of forests (Egge, Proposition 2.8). -/

namespace Egge
open Fo

/-- One-line notation (0-based) of the involution of a forest: a leaf is a fixed point, an arc
with child forest `c` of size `s` is the block `(s+1) c^{+1} 0`. Identity beyond the size. -/
def w : Fo → ℕ → ℕ
  | nil, i => i
  | leaf r, i => if i = 0 then 0 else w r (i - 1) + 1
  | arc c r, i => if i = 0 then c.size + 1 else if i ≤ c.size then w c (i - 1) + 1
      else if i = c.size + 1 then 0 else w r (i - (c.size + 2)) + (c.size + 2)

lemma w_lt (F : Fo) : ∀ i < F.size, w F i < F.size := by
  induction F with
  | nil => intro i hi; simp [size] at hi
  | leaf r ih =>
    intro i hi; simp only [size] at hi ⊢; simp only [w]
    split_ifs with h0
    · omega
    · have := ih (i - 1) (by omega); omega
  | arc c r ihc ihr =>
    intro i hi; simp only [size] at hi ⊢; simp only [w]
    split_ifs with h0 h1 h2
    · omega
    · have := ihc (i - 1) (by omega); omega
    · omega
    · have := ihr (i - (c.size + 2)) (by omega); omega

lemma w_inv (F : Fo) : ∀ i < F.size, w F (w F i) = i := by
  induction F with
  | nil => intro i hi; simp [size] at hi
  | leaf r ih =>
    intro i hi; simp only [size] at hi
    by_cases h0 : i = 0
    · subst h0; simp [w]
    · have h1 := w_lt r (i - 1) (by omega)
      have h2 := ih (i - 1) (by omega)
      simp only [w, h0, if_false, Nat.add_sub_cancel, Nat.add_one_ne_zero]
      omega
  | arc c r ihc ihr =>
    intro i hi; simp only [size] at hi
    by_cases h0 : i = 0
    · subst h0; simp [w]
    by_cases h1 : i ≤ c.size
    · have g1 := w_lt c (i - 1) (by omega)
      have g2 := ihc (i - 1) (by omega)
      have e : w (arc c r) i = w c (i - 1) + 1 := by simp [w, h0, h1]
      rw [e]
      have e2 : w (arc c r) (w c (i - 1) + 1) = w c (w c (i - 1)) + 1 := by
        simp only [w]; rw [if_neg (by omega), if_pos (by omega)]; simp
      rw [e2, g2]; omega
    by_cases h2 : i = c.size + 1
    · subst h2; simp [w]
    · have g1 := w_lt r (i - (c.size + 2)) (by omega)
      have g2 := ihr (i - (c.size + 2)) (by omega)
      have e : w (arc c r) i = w r (i - (c.size + 2)) + (c.size + 2) := by
        simp only [w]; rw [if_neg h0, if_neg h1, if_neg h2]
      rw [e]
      have e2 : w (arc c r) (w r (i - (c.size + 2)) + (c.size + 2)) =
          w r (w r (i - (c.size + 2))) + (c.size + 2) := by
        simp only [w]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
      rw [e2, g2]; omega

/-- Containment of a pattern `τ` in the first `n` values of `g`. -/
def cn {m : ℕ} (g : ℕ → ℕ) (n : ℕ) (τ : Fin m → ℕ) : Prop :=
  ∃ f : Fin m → ℕ, StrictMono f ∧ (∀ a, f a < n) ∧ ∀ a b, g (f a) < g (f b) ↔ τ a < τ b

/-- The pattern `3412` (0-based values `2 3 0 1`). -/
def p3412 : Fin 4 → ℕ := ![2, 3, 0, 1]

lemma cn3412 (g : ℕ → ℕ) (n : ℕ) : cn g n p3412 ↔ ∃ p0 p1 p2 p3, p0 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧
    p3 < n ∧ g p2 < g p3 ∧ g p3 < g p0 ∧ g p0 < g p1 := by
  constructor
  · rintro ⟨f, hf, hn, h⟩
    refine ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide), hn 3,
      (h 2 3).2 (by decide), (h 3 0).2 (by decide), (h 0 1).2 (by decide)⟩
  · rintro ⟨p0, p1, p2, p3, h01, h12, h23, h3, v23, v30, v01⟩
    refine ⟨![p0, p1, p2, p3], ?_, ?_, ?_⟩
    · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i <;> simp <;> omega
    · intro a; fin_cases a <;> simp <;> omega
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [p3412] <;> omega

lemma avoid (F : Fo) : ¬ cn (w F) F.size p3412 := by
  rw [cn3412]
  induction F with
  | nil => rintro ⟨_, _, _, p3, -, -, -, h, -⟩; simp [size] at h
  | leaf r ih =>
    rintro ⟨p0, p1, p2, p3, h01, h12, h23, h3, v23, v30, v01⟩
    simp only [size] at h3
    have hp0 : p0 ≠ 0 := by rintro rfl; simp [w] at v30
    apply ih
    refine ⟨p0 - 1, p1 - 1, p2 - 1, p3 - 1, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
    simp only [w, if_neg (show p0 ≠ 0 by omega), if_neg (show p1 ≠ 0 by omega),
      if_neg (show p2 ≠ 0 by omega), if_neg (show p3 ≠ 0 by omega)] at v23 v30 v01 <;> omega
  | arc c r ihc ihr =>
    rintro ⟨p0, p1, p2, p3, h01, h12, h23, h3, v23, v30, v01⟩
    simp only [size] at h3
    set s := c.size
    -- values in the two blocks
    have lo : ∀ i, i ≤ s + 1 → w (arc c r) i ≤ s + 1 := by
      intro i hi; simp only [w]
      split_ifs with a b d
      · omega
      · have := w_lt c (i - 1) (by omega); omega
      · omega
      · omega
    have hi : ∀ i, s + 2 ≤ i → s + 2 ≤ w (arc c r) i := by
      intro i hi; simp only [w]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      omega
    by_cases a0 : s + 2 ≤ p0
    · apply ihr
      have e : ∀ i, s + 2 ≤ i → w (arc c r) i = w r (i - (s + 2)) + (s + 2) := by
        intro i hi; simp only [w]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [e p0 a0, e p1 (by omega), e p2 (by omega), e p3 (by omega)] at *
      exact ⟨p0 - (s + 2), p1 - (s + 2), p2 - (s + 2), p3 - (s + 2), by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩
    by_cases a3 : s + 2 ≤ p3
    · have := lo p0 (by omega); have := hi p3 a3; omega
    have hp0 : p0 ≠ 0 := by
      rintro rfl
      have := lo p1 (by omega)
      have e0 : w (arc c r) 0 = s + 1 := by simp [w, s]
      omega
    have hp3 : p3 ≠ s + 1 := by
      rintro rfl
      have : w (arc c r) (s + 1) = 0 := by simp [w, s]
      omega
    apply ihc
    have e : ∀ i, 1 ≤ i → i ≤ s → w (arc c r) i = w c (i - 1) + 1 := by
      intro i h1 h2; simp only [w]; rw [if_neg (by omega), if_pos h2]
    rw [e p0 (by omega) (by omega), e p1 (by omega) (by omega), e p2 (by omega) (by omega),
      e p3 (by omega) (by omega)] at *
    exact ⟨p0 - 1, p1 - 1, p2 - 1, p3 - 1, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega⟩

lemma w_inj {F F' : Fo} (hs : F.size = F'.size) (h : ∀ i < F.size, w F i = w F' i) : F = F' := by
  induction F generalizing F' with
  | nil => cases F' <;> simp_all [size]
  | leaf r ih =>
    cases F' with
    | nil => simp [size] at hs
    | leaf r' =>
      simp only [size] at hs
      congr 1
      apply ih (by omega)
      intro i hi
      have := h (i + 1) (by simp [size]; omega)
      simp [w] at this; exact this
    | arc c' r' => have := h 0 (by simp [size]); simp [w] at this
  | arc c r ihc ihr =>
    cases F' with
    | nil => simp [size] at hs
    | leaf r' => have := h 0 (by simp [size]); simp [w] at this
    | arc c' r' =>
      simp only [size] at hs
      have h0 := h 0 (by simp [size])
      simp only [w, if_true] at h0
      have hc : c.size = c'.size := by omega
      congr 1
      · apply ihc hc
        intro i hi
        have := h (i + 1) (by simp [size]; omega)
        simp only [w] at this
        rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)] at this
        simpa using this
      · apply ihr (by omega)
        intro i hi
        have := h (i + c.size + 2) (by simp [size]; omega)
        simp only [w] at this
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)] at this
        rw [← hc] at this
        have e : i + c.size + 2 - (c.size + 2) = i := by omega
        rw [e] at this; omega

/-- Shifting a block of an involution. -/
lemma sub_avoid {g : ℕ → ℕ} {n s m : ℕ} (hsm : s + m ≤ n) (hv : ∀ i < m, s ≤ g (i + s))
    (hav : ¬ cn g n p3412) : ¬ cn (fun i => g (i + s) - s) m p3412 := by
  rw [cn3412] at hav ⊢
  rintro ⟨p0, p1, p2, p3, h01, h12, h23, h3, v23, v30, v01⟩
  have := hv p0 (by omega); have := hv p1 (by omega); have := hv p2 (by omega)
  have := hv p3 (by omega)
  exact hav ⟨p0 + s, p1 + s, p2 + s, p3 + s, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

/-- Proposition 2.8: every 3412-avoiding involution of `{0, …, n-1}` is the involution of a
forest. -/
theorem w_surj : ∀ n (g : ℕ → ℕ), (∀ i < n, g i < n) → (∀ i < n, g (g i) = i) →
    ¬ cn g n p3412 → ∃ F : Fo, F.size = n ∧ ∀ i < n, w F i = g i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hr hinv hav
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨nil, rfl, fun i hi => by omega⟩
    -- the shifted block `g (· + s) - s` on `m` points
    have sub : ∀ s m, s + m ≤ n → m < n → (∀ i < m, s ≤ g (i + s) ∧ g (i + s) < s + m) →
        ∃ F : Fo, F.size = m ∧ ∀ i < m, w F i = g (i + s) - s := by
      intro s m hsm hm hv
      refine ih m hm _ (fun i hi => by have := hv i hi; omega) (fun i hi => ?_)
        (sub_avoid hsm (fun i hi => (hv i hi).1) hav)
      have h1 := hv i hi
      have h2 := hinv (i + s) (by omega)
      show g (g (i + s) - s + s) - s = i
      rw [show g (i + s) - s + s = g (i + s) by omega, h2]; omega
    set k := g 0 with hk
    have gk : g k = 0 := hinv 0 hn
    have hkn : k < n := hr 0 hn
    rcases Nat.eq_zero_or_pos k with k0 | k0
    · -- a leaf
      obtain ⟨F, hF, hw⟩ := sub 1 (n - 1) (by omega) (by omega) (fun i hi => by
        have h1 := hr (i + 1) (by omega)
        refine ⟨?_, by omega⟩
        by_contra h0; push_neg at h0
        have : g (i + 1) = 0 := by omega
        have h2 := hinv (i + 1) (by omega); rw [this] at h2; omega)
      refine ⟨leaf F, by simp [size]; omega, fun i hi => ?_⟩
      by_cases h0 : i = 0
      · subst h0; simp [w]; omega
      · rw [show w (leaf F) i = w F (i - 1) + 1 by simp [w, h0]]
        rw [hw (i - 1) (by omega)]
        have h1 : g (i - 1 + 1) ≥ 1 := by
          rw [show i - 1 + 1 = i by omega]
          by_contra h3; push_neg at h3
          have : g i = 0 := by omega
          have h2 := hinv i hi; rw [this] at h2; omega
        rw [show i - 1 + 1 = i by omega] at h1 ⊢; omega
    · -- an arc from 0 to k
      have inner : ∀ i, 1 ≤ i → i < k → 1 ≤ g i ∧ g i < k := by
        intro i h1 h2
        have gi := hr i (by omega)
        have ii := hinv i (by omega)
        have ne0 : g i ≠ 0 := by intro h; rw [h] at ii; omega
        have nek : g i ≠ k := by intro h; rw [h, gk] at ii; omega
        refine ⟨by omega, ?_⟩
        by_contra hgt; push_neg at hgt
        apply hav; rw [cn3412]
        exact ⟨0, i, k, g i, by omega, by omega, by omega, gi, by rw [gk, ii]; omega,
          by rw [ii]; omega, by omega⟩
      have outer : ∀ i, k < i → i < n → k < g i := by
        intro i h1 h2
        have gi := hr i h2
        have ii := hinv i h2
        by_contra hle; push_neg at hle
        rcases Nat.eq_zero_or_pos (g i) with h0 | h0
        · rw [h0] at ii; omega
        rcases eq_or_lt_of_le hle with hk' | hk'
        · rw [hk', gk] at ii; omega
        · have := inner (g i) h0 hk'; rw [ii] at this; omega
      obtain ⟨Fc, hFc, hwc⟩ := sub 1 (k - 1) (by omega) (by omega) (fun i hi => by
        have := inner (i + 1) (by omega) (by omega); omega)
      obtain ⟨Fr, hFr, hwr⟩ := sub (k + 1) (n - k - 1) (by omega) (by omega) (fun i hi => by
        have := outer (i + (k + 1)) (by omega) (by omega)
        have := hr (i + (k + 1)) (by omega); omega)
      refine ⟨arc Fc Fr, by simp [size]; omega, fun i hi => ?_⟩
      simp only [w]
      split_ifs with h0 h1 h2
      · subst h0; omega
      · rw [hwc (i - 1) (by omega), show i - 1 + 1 = i by omega]
        have := inner i (by omega) (by omega); omega
      · rw [show i = k by omega]; exact gk.symm
      · rw [hFc, hwr (i - (k - 1 + 2)) (by omega), show i - (k - 1 + 2) + (k + 1) = i by omega]
        have := outer i (by omega) hi; omega

end Egge

end EG4

section EG5

/-! Layered containment in point sets, and Lemma 2: the involution of a forest contains
`[l_1, …, l_m]` iff the forest has non-nested nodes of capacities `≥ l_i` from left to right. -/

namespace Egge
open Fo

abbrev Pt := ℕ × ℕ

/-- `q` is strictly NE of `p`. -/
def NE (p q : Pt) : Prop := p.1 < q.1 ∧ p.2 < q.2

/-- `S` contains decreasing chains of sizes `L_1, L_2, …`, each strictly SW of the next. -/
def lcS : Set Pt → List ℕ → Prop
  | _, [] => True
  | S, l :: L => ∃ g : Fin l → Pt, (∀ a, g a ∈ S) ∧ StrictMono (fun a => (g a).1) ∧
      StrictAnti (fun a => (g a).2) ∧ lcS {q | q ∈ S ∧ ∀ a, NE (g a) q} L

lemma lcS_mono {S S' : Set Pt} (hS : S ⊆ S') {L : List ℕ} (h : lcS S L) : lcS S' L := by
  induction L generalizing S S' with
  | nil => trivial
  | cons l L ih =>
    obtain ⟨g, hg, hm, ha, hr⟩ := h
    exact ⟨g, fun a => hS (hg a), hm, ha,
      ih (S := {q | q ∈ S ∧ ∀ a, NE (g a) q}) (fun q hq => ⟨hS hq.1, hq.2⟩) hr⟩

lemma lcS_empty {L : List ℕ} (hpos : ∀ l ∈ L, 1 ≤ l) : lcS ∅ L ↔ L = [] := by
  cases L with
  | nil => simp [lcS]
  | cons l L =>
    simp only [lcS, reduceCtorEq, iff_false]
    rintro ⟨g, hg, -⟩
    exact hg ⟨0, hpos l (by simp)⟩

lemma lcS_union {S1 S2 : Set Pt} (hsep : ∀ p ∈ S1, ∀ q ∈ S2, NE p q) (L : List ℕ) :
    lcS (S1 ∪ S2) L ↔ ∃ L1 L2, L = L1 ++ L2 ∧ lcS S1 L1 ∧ lcS S2 L2 := by
  induction L generalizing S1 S2 with
  | nil => exact ⟨fun _ => ⟨[], [], rfl, trivial, trivial⟩, fun _ => trivial⟩
  | cons l L ih =>
    constructor
    · rintro ⟨g, hg, hm, ha, hr⟩
      by_cases hall : ∀ a, g a ∈ S1
      · have hreg : {q | q ∈ S1 ∪ S2 ∧ ∀ a, NE (g a) q} =
            {q | q ∈ S1 ∧ ∀ a, NE (g a) q} ∪ S2 := by
          ext q; simp only [Set.mem_setOf_eq, Set.mem_union]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr h1
          · rintro (⟨h1, h2⟩ | h1)
            · exact ⟨Or.inl h1, h2⟩
            · exact ⟨Or.inr h1, fun a => hsep _ (hall a) _ h1⟩
        rw [hreg] at hr
        obtain ⟨M1, M2, rfl, h1, h2⟩ :=
          (ih (fun p (hp : p ∈ S1 ∧ ∀ a, NE (g a) p) q hq => hsep p hp.1 q hq)).1 hr
        exact ⟨l :: M1, M2, rfl, ⟨g, hall, hm, ha, h1⟩, h2⟩
      · push_neg at hall
        obtain ⟨a, ha1⟩ := hall
        have ha2 : g a ∈ S2 := (hg a).resolve_left ha1
        have hall2 : ∀ b, g b ∈ S2 := by
          intro b
          refine (hg b).resolve_left fun hb => ?_
          have hne := hsep _ hb _ ha2
          have h1 : b < a := (StrictMono.lt_iff_lt hm).1 hne.1
          have h2 : a < b := by
            rcases lt_trichotomy a b with h | h | h
            · exact h
            · subst h; exact absurd hne.2 (lt_irrefl _)
            · exact absurd (ha h) (not_lt.2 hne.2.le)
          exact lt_asymm h1 h2
        refine ⟨[], l :: L, rfl, trivial, g, hall2, hm, ha, lcS_mono ?_ hr⟩
        rintro q ⟨hq1 | hq1, hq2⟩
        · exact absurd (hsep _ hq1 _ ha2) (fun h => lt_asymm h.1 (hq2 a).1)
        · exact ⟨hq1, hq2⟩
    · rintro ⟨L1, L2, he, h1, h2⟩
      cases L1 with
      | nil =>
        simp only [List.nil_append] at he
        subst he
        obtain ⟨g, hg, hm, ha, hr⟩ := h2
        refine ⟨g, fun a => Or.inr (hg a), hm, ha, lcS_mono ?_ hr⟩
        intro q hq; exact ⟨Or.inr hq.1, hq.2⟩
      | cons l' M1 =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨g, hg, hm, ha, hr⟩ := h1
        refine ⟨g, fun a => Or.inl (hg a), hm, ha, lcS_mono ?_
          ((ih (S1 := {q | q ∈ S1 ∧ ∀ a, NE (g a) q}) (S2 := S2)
            (fun p (hp : p ∈ S1 ∧ ∀ a, NE (g a) p) q hq => hsep p hp.1 q hq)).2
              ⟨M1, L2, rfl, hr, h2⟩)⟩
        rintro q (⟨hq1, hq2⟩ | hq1)
        · exact ⟨Or.inl hq1, hq2⟩
        · exact ⟨Or.inr hq1, fun a => hsep _ (hg a) _ hq1⟩

/-- Shift both coordinates by `d`. -/
def sh (d : ℕ) (S : Set Pt) : Set Pt := (fun p : Pt => (p.1 + d, p.2 + d)) '' S

lemma lcS_sh (d : ℕ) (S : Set Pt) (L : List ℕ) : lcS (sh d S) L ↔ lcS S L := by
  induction L generalizing S with
  | nil => exact Iff.rfl
  | cons l L ih =>
    constructor
    · rintro ⟨g, hg, hm, ha, hr⟩
      have hg' : ∀ a, ∃ p ∈ S, g a = (p.1 + d, p.2 + d) := fun a => by
        obtain ⟨p, hp, e⟩ := hg a; exact ⟨p, hp, e.symm⟩
      choose p hp hpe using hg'
      refine ⟨p, hp, fun a b hab => ?_, fun a b hab => ?_, ?_⟩
      · have h : (g a).1 < (g b).1 := hm hab
        rw [hpe, hpe] at h; show (p a).1 < (p b).1; simp only at h; omega
      · have h : (g b).2 < (g a).2 := ha hab
        rw [hpe, hpe] at h; show (p b).2 < (p a).2; simp only at h; omega
      · rw [← ih]
        refine lcS_mono ?_ hr
        rintro q ⟨⟨q0, hq0, rfl⟩, hq⟩
        refine ⟨q0, ⟨hq0, fun a => ?_⟩, rfl⟩
        have := hq a; simp only [NE, hpe] at this ⊢; omega
    · rintro ⟨g, hg, hm, ha, hr⟩
      refine ⟨fun a => ((g a).1 + d, (g a).2 + d), fun a => ⟨g a, hg a, rfl⟩,
        fun a b hab => by have := hm hab; simp only at this ⊢; omega,
        fun a b hab => by have := ha hab; simp only at this ⊢; omega, ?_⟩
      rw [← ih] at hr
      refine lcS_mono ?_ hr
      rintro q ⟨q0, ⟨hq0, hq⟩, rfl⟩
      refine ⟨⟨q0, hq0, rfl⟩, fun a => ?_⟩
      have := hq a; simp only [NE] at this ⊢; omega

/-- The points `(i, g i)`, `i < n`. -/
def pts (g : ℕ → ℕ) (n : ℕ) : Set Pt := {p | p.1 < n ∧ p.2 = g p.1}

lemma lcS_single (p : Pt) {L : List ℕ} (hpos : ∀ l ∈ L, 1 ≤ l) :
    lcS {p} L ↔ L = [] ∨ ∃ l, L = [l] ∧ l ≤ 1 := by
  cases L with
  | nil => simp [lcS]
  | cons l M =>
    simp only [lcS, reduceCtorEq, false_or, List.cons.injEq]
    constructor
    · rintro ⟨g, hg, hm, -, hr⟩
      have hl : l ≤ 1 := by
        by_contra h
        have : (g ⟨0, by omega⟩).1 < (g ⟨1, by omega⟩).1 :=
          hm (show (⟨0, by omega⟩ : Fin l) < ⟨1, by omega⟩ from Fin.mk_lt_mk.2 (by omega))
        simp only [Set.mem_singleton_iff] at hg
        rw [hg, hg] at this; exact lt_irrefl _ this
      have hl1 := hpos l (by simp)
      refine ⟨l, ⟨rfl, ?_⟩, hl⟩
      have hreg : {q | q ∈ ({p} : Set Pt) ∧ ∀ a, NE (g a) q} = ∅ := by
        ext q; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro rfl h
        have := h ⟨0, by omega⟩
        rw [show g ⟨0, by omega⟩ = q from hg _] at this
        exact lt_irrefl _ this.1
      rw [hreg, lcS_empty (fun x hx => hpos x (by simp [hx]))] at hr
      exact hr
    · rintro ⟨l', ⟨rfl, rfl⟩, hl⟩
      refine ⟨fun _ => p, fun _ => rfl, fun a b hab => ?_, fun a b hab => ?_, trivial⟩
      · exfalso; have := a.isLt; have := b.isLt; have := Fin.lt_def.1 hab; omega
      · exfalso; have := a.isLt; have := b.isLt; have := Fin.lt_def.1 hab; omega

lemma pts_nil : pts (w nil) nil.size = ∅ := by
  ext p; simp [pts, size]

lemma pts_leaf (r : Fo) :
    pts (w (leaf r)) (leaf r).size = {(0, 0)} ∪ sh 1 (pts (w r) r.size) := by
  ext ⟨x, y⟩
  simp only [pts, size, sh, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨h1, rfl⟩
    by_cases h0 : x = 0
    · subst h0; left; simp [w]
    · right; refine ⟨x - 1, w r (x - 1), ⟨by omega, rfl⟩, by omega, ?_⟩
      simp [w, h0]
  · rintro (⟨rfl, rfl⟩ | ⟨a, b, ⟨h1, rfl⟩, rfl, rfl⟩)
    · simp [w]
    · refine ⟨by omega, ?_⟩; simp [w]

/-- The block of an arc: corners `(0, s+1)`, `(s+1, 0)` and the shifted child points. -/
def Blk (c : Fo) : Set Pt := {(0, c.size + 1)} ∪ sh 1 (pts (w c) c.size) ∪ {(c.size + 1, 0)}

lemma pts_arc (c r : Fo) :
    pts (w (arc c r)) (arc c r).size = Blk c ∪ sh (c.size + 2) (pts (w r) r.size) := by
  ext ⟨x, y⟩
  simp only [pts, size, sh, Blk, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨h1, rfl⟩
    by_cases h0 : x = 0
    · subst h0; left; left; left; simp [w]
    by_cases h2 : x ≤ c.size
    · left; left; right
      refine ⟨x - 1, w c (x - 1), ⟨by omega, rfl⟩, by omega, ?_⟩
      simp [w, h0, h2]
    by_cases h3 : x = c.size + 1
    · subst h3; left; right; simp [w]
    · right
      refine ⟨x - (c.size + 2), w r (x - (c.size + 2)), ⟨by omega, rfl⟩, by omega, ?_⟩
      simp only [w]; rw [if_neg h0, if_neg h2, if_neg h3]
  · rintro (((⟨rfl, rfl⟩ | ⟨a, b, ⟨h1, rfl⟩, rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨a, b, ⟨h1, rfl⟩, rfl, rfl⟩)
    · simp [w]
    · refine ⟨by omega, ?_⟩; simp only [w]; rw [if_neg (by omega), if_pos (by omega)]; simp
    · refine ⟨by omega, ?_⟩; simp [w]
    · refine ⟨by omega, ?_⟩; simp only [w]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp

lemma inner_bd {c : Fo} {p : Pt} (hp : p ∈ sh 1 (pts (w c) c.size)) :
    1 ≤ p.1 ∧ p.1 ≤ c.size ∧ 1 ≤ p.2 ∧ p.2 ≤ c.size := by
  obtain ⟨⟨x, y⟩, ⟨h1, h2⟩, rfl⟩ := hp
  simp only at h1 h2 ⊢
  have := w_lt c x h1; omega

lemma blk_bd {c : Fo} {p : Pt} (hp : p ∈ Blk c) : p.1 ≤ c.size + 1 ∧ p.2 ≤ c.size + 1 := by
  rcases hp with (hp | hp) | hp
  · rw [Set.mem_singleton_iff] at hp; subst hp; simp
  · have := inner_bd hp; omega
  · rw [Set.mem_singleton_iff] at hp; subst hp; simp

/-- The block lemma. -/
lemma lcS_blk (c : Fo) (hdec : ∀ l, 1 ≤ l → (lcS (sh 1 (pts (w c) c.size)) [l] ↔ l ≤ c.mc))
    {L : List ℕ} (hpos : ∀ l ∈ L, 1 ≤ l) :
    lcS (Blk c) L ↔ lcS (sh 1 (pts (w c) c.size)) L ∨ ∃ l, L = [l] ∧ l ≤ c.mc + 2 := by
  set s := c.size
  set I := sh 1 (pts (w c) s)
  have hIB : I ⊆ Blk c := fun p hp => Or.inl (Or.inr hp)
  cases L with
  | nil => simp [lcS]
  | cons l M =>
    have hl1 := hpos l (by simp)
    constructor
    · rintro ⟨g, hg, hm, ha, hr⟩
      -- length bound: interior points of the chain lie in `I`
      have hlen : l ≤ c.mc + 2 := by
        by_contra hlt; push_neg at hlt
        have hint : ∀ a : Fin (l - 2), g ⟨a + 1, by omega⟩ ∈ I := by
          intro a
          rcases hg ⟨a + 1, by omega⟩ with (h | h) | h
          · rw [Set.mem_singleton_iff] at h
            have := hm (show (⟨0, by omega⟩ : Fin l) < ⟨a + 1, by omega⟩ from
              Fin.mk_lt_mk.2 (by omega))
            simp only [h] at this; omega
          · exact h
          · rw [Set.mem_singleton_iff] at h
            have := ha (show (⟨a + 1, by omega⟩ : Fin l) < ⟨l - 1, by omega⟩ from
              Fin.mk_lt_mk.2 (by omega))
            simp only [h] at this; omega
        have := (hdec (l - 2) (by omega)).1 ⟨fun a => g ⟨a + 1, by omega⟩, hint,
          fun a b hab => hm (Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 hab; omega)),
          fun a b hab => ha (Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 hab; omega)), trivial⟩
        omega
      by_cases hin : ∀ a, g a ∈ I
      · left
        refine ⟨g, hin, hm, ha, lcS_mono ?_ hr⟩
        rintro q ⟨hq1, hq2⟩
        refine ⟨?_, hq2⟩
        have h0 := hq2 ⟨0, by omega⟩
        have b0 := inner_bd (hin ⟨0, by omega⟩)
        rcases hq1 with (h | h) | h
        · rw [Set.mem_singleton_iff] at h; subst h; simp [NE] at h0 <;> omega
        · exact h
        · rw [Set.mem_singleton_iff] at h; subst h; simp [NE] at h0 <;> omega
      · right
        push_neg at hin
        obtain ⟨a, ha'⟩ := hin
        have hcorner : g a = (0, s + 1) ∨ g a = (s + 1, 0) := by
          rcases hg a with (h | h) | h
          · exact Or.inl h
          · exact absurd h ha'
          · exact Or.inr h
        have hreg : {q | q ∈ Blk c ∧ ∀ a, NE (g a) q} = ∅ := by
          ext q
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hq h
          have := h a
          have bq := blk_bd hq
          rcases hcorner with e | e <;> rw [e] at this <;> simp only [NE] at this
          · rcases hq with (h' | h') | h'
            · rw [Set.mem_singleton_iff] at h'; subst h'; simp at this
            · have := inner_bd h'; omega
            · rw [Set.mem_singleton_iff] at h'; subst h'; simp at this
          · omega
        rw [hreg, lcS_empty (fun x hx => hpos x (by simp [hx]))] at hr
        exact ⟨l, by rw [hr], hlen⟩
    · rintro (h | ⟨l', he, hl⟩)
      · exact lcS_mono hIB h
      · simp only [List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        -- a chain of `l - 2` interior points
        obtain ⟨h, hh, hhm, hha⟩ : ∃ h : Fin (l - 2) → Pt, (∀ a, h a ∈ I) ∧
            StrictMono (fun a => (h a).1) ∧ StrictAnti (fun a => (h a).2) := by
          by_cases hm0 : l - 2 = 0
          · refine ⟨fun a => absurd a.isLt (by omega), fun a => absurd a.isLt (by omega),
              fun a => absurd a.isLt (by omega), fun a => absurd a.isLt (by omega)⟩
          · obtain ⟨h, hh, hhm, hha, -⟩ := (hdec (l - 2) (by omega)).2 (by omega)
            exact ⟨h, hh, hhm, hha⟩
        let g : Fin l → Pt := fun a =>
          if h0 : (a : ℕ) = 0 then (0, s + 1) else if h1 : (a : ℕ) = l - 1 then (s + 1, 0)
          else h ⟨a - 1, by have := a.isLt; omega⟩
        have bd : ∀ a : Fin (l - 2), 1 ≤ (h a).1 ∧ (h a).1 ≤ s ∧ 1 ≤ (h a).2 ∧ (h a).2 ≤ s :=
          fun a => inner_bd (hh a)
        refine ⟨g, fun a => ?_, fun a b hab => ?_, fun a b hab => ?_, trivial⟩
        · simp only [g]
          split_ifs
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr rfl
          · exact hIB (hh _)
        · have hab' := Fin.lt_def.1 hab
          simp only [g]
          split_ifs <;> first
            | omega
            | (have := bd ⟨a - 1, by omega⟩; omega)
            | (have := bd ⟨b - 1, by omega⟩; omega)
            | exact hhm (Fin.mk_lt_mk.2 (by omega))
        · have hab' := Fin.lt_def.1 hab
          simp only [g]
          split_ifs <;> first
            | omega
            | (have := bd ⟨a - 1, by omega⟩; omega)
            | (have := bd ⟨b - 1, by omega⟩; omega)
            | exact hha (Fin.mk_lt_mk.2 (by omega))

/-- **Lemma 2.** -/
theorem lemma2 (F : Fo) {L : List ℕ} (hpos : ∀ l ∈ L, 1 ≤ l) :
    lcS (pts (w F) F.size) L ↔ F.cont L := by
  induction F generalizing L with
  | nil => rw [pts_nil, lcS_empty hpos]; rfl
  | leaf r ih =>
    rw [pts_leaf, lcS_union]
    · simp only [cont]
      constructor
      · rintro ⟨L1, L2, rfl, h1, h2⟩
        have p1 : ∀ l ∈ L1, 1 ≤ l := fun l hl => hpos l (by simp [hl])
        have p2 : ∀ l ∈ L2, 1 ≤ l := fun l hl => hpos l (by simp [hl])
        rw [lcS_sh, ih p2] at h2
        rcases (lcS_single _ p1).1 h1 with rfl | ⟨l, rfl, hl⟩
        · exact Or.inl h2
        · exact Or.inr ⟨l, L2, rfl, hl, h2⟩
      · rintro (h | ⟨l, L', rfl, hl, h⟩)
        · exact ⟨[], L, rfl, trivial, by rw [lcS_sh, ih hpos]; exact h⟩
        · have p2 : ∀ l ∈ L', 1 ≤ l := fun x hx => hpos x (by simp [hx])
          exact ⟨[l], L', rfl, (lcS_single _ (fun x hx => hpos x (by simp_all))).2
            (Or.inr ⟨l, rfl, hl⟩), by rw [lcS_sh, ih p2]; exact h⟩
    · rintro p hp q ⟨⟨x, y⟩, -, rfl⟩
      rw [Set.mem_singleton_iff] at hp; subst hp
      simp [NE]
  | arc c r ihc ihr =>
    have hdec : ∀ l, 1 ≤ l → (lcS (sh 1 (pts (w c) c.size)) [l] ↔ l ≤ c.mc) := by
      intro l hl
      rw [lcS_sh, ihc (by simpa using hl)]
      exact ⟨le_mc_of_cont, cont_single hl⟩
    rw [pts_arc, lcS_union]
    · simp only [cont]
      constructor
      · rintro ⟨L1, L2, rfl, h1, h2⟩
        have p1 : ∀ l ∈ L1, 1 ≤ l := fun l hl => hpos l (by simp [hl])
        have p2 : ∀ l ∈ L2, 1 ≤ l := fun l hl => hpos l (by simp [hl])
        rw [lcS_sh, ihr p2] at h2
        rcases (lcS_blk c hdec p1).1 h1 with h | ⟨l, rfl, hl⟩
        · rw [lcS_sh, ihc p1] at h
          exact Or.inl ⟨L1, L2, rfl, h, h2⟩
        · exact Or.inr ⟨l, L2, rfl, hl, h2⟩
      · rintro (⟨L1, L2, rfl, h1, h2⟩ | ⟨l, L', rfl, hl, h⟩)
        · have p1 : ∀ l ∈ L1, 1 ≤ l := fun l hl => hpos l (by simp [hl])
          have p2 : ∀ l ∈ L2, 1 ≤ l := fun l hl => hpos l (by simp [hl])
          refine ⟨L1, L2, rfl, (lcS_blk c hdec p1).2 (Or.inl ?_), ?_⟩
          · rw [lcS_sh, ihc p1]; exact h1
          · rw [lcS_sh, ihr p2]; exact h2
        · have p2 : ∀ l ∈ L', 1 ≤ l := fun x hx => hpos x (by simp [hx])
          refine ⟨[l], L', rfl, (lcS_blk c hdec (fun x hx => hpos x (by simp_all))).2
            (Or.inr ⟨l, rfl, hl⟩), ?_⟩
          rw [lcS_sh, ihr p2]; exact h
    · rintro p hp q ⟨⟨x, y⟩, -, rfl⟩
      have := blk_bd hp
      simp only [NE]; omega

end Egge

end EG5

section EG6
open Finset PowerSeries

/-! Patterns in permutations, the layered permutation, and Egge's Conjecture 6.10. -/

namespace Egge
open Fo

/-- `σ` contains the pattern whose values are `τ` (only their relative order matters). -/
def contains {n m : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Fin m → ℕ) : Prop :=
  ∃ f : Fin m → Fin n, StrictMono f ∧ ∀ a b, σ (f a) < σ (f b) ↔ τ a < τ b

/-- The layered permutation `[l_1, …, l_m] = δ_{l_1} ⊕ ⋯ ⊕ δ_{l_m}` (0-based values):
`l_1 - 1, …, 0, l_1 + l_2 - 1, …, l_1, …`. -/
def layered : (L : List ℕ) → Fin L.sum → ℕ
  | [] => fun a => a.elim0
  | l :: L => Fin.append (fun a : Fin l => l - 1 - a) (fun b => l + layered L b)

/-- Containment of a pattern in a set of points. -/
def cnS {m : ℕ} (S : Set Pt) (τ : Fin m → ℕ) : Prop :=
  ∃ f : Fin m → Pt, (∀ a, f a ∈ S) ∧ StrictMono (fun a => (f a).1) ∧
    ∀ a b, (f a).2 < (f b).2 ↔ τ a < τ b

lemma cnS_layered (L : List ℕ) (S : Set Pt) : cnS S (layered L) ↔ lcS S L := by
  induction L generalizing S with
  | nil =>
    exact ⟨fun _ => trivial, fun _ => ⟨fun a => a.elim0, fun a => a.elim0,
      fun a => a.elim0, fun a => a.elim0⟩⟩
  | cons l L ih =>
    change cnS (m := l + L.sum) S
      (Fin.append (fun a : Fin l => l - 1 - (a : ℕ)) (fun b => l + layered L b)) ↔ _
    set τ : Fin (l + L.sum) → ℕ :=
      Fin.append (fun a : Fin l => l - 1 - (a : ℕ)) (fun b => l + layered L b) with hτ
    have eL : ∀ a : Fin l, τ (Fin.castAdd L.sum a) = l - 1 - a := fun a => by simp [hτ]
    have eR : ∀ b : Fin L.sum, τ (Fin.natAdd l b) = l + layered L b := fun b => by simp [hτ]
    have cL : ∀ a : Fin l, ((Fin.castAdd L.sum a : Fin (l + L.sum)) : ℕ) = a := fun a => rfl
    have cR : ∀ b : Fin L.sum, ((Fin.natAdd l b : Fin (l + L.sum)) : ℕ) = l + b := fun b => rfl
    constructor
    · rintro ⟨f, hf, hm, hp⟩
      refine ⟨fun a => f (Fin.castAdd L.sum a), fun a => hf _,
        fun a b hab => hm (Fin.lt_def.2 (by rw [cL, cL]; exact hab)), fun a b hab => ?_, ?_⟩
      · show (f (Fin.castAdd L.sum b)).2 < (f (Fin.castAdd L.sum a)).2
        refine (hp _ _).2 ?_
        rw [eL, eL]; have := a.isLt; have := Fin.lt_def.1 hab; omega
      · rw [← ih]
        refine ⟨fun b => f (Fin.natAdd l b), fun b => ⟨hf _, fun a => ⟨?_, ?_⟩⟩,
          fun a b hab => hm (Fin.lt_def.2 ?_), fun a b => ?_⟩
        · exact hm (Fin.lt_def.2 (by have := a.isLt; rw [cL, cR]; omega))
        · exact (hp _ _).2 (by rw [eL, eR]; omega)
        · rw [cR, cR]; have := Fin.lt_def.1 hab; omega
        · show (f (Fin.natAdd l a)).2 < (f (Fin.natAdd l b)).2 ↔ _
          rw [hp, eR, eR]; omega
    · rintro ⟨g, hg, hgm, hga, hr⟩
      rw [← ih] at hr
      obtain ⟨h, hh, hhm, hhp⟩ := hr
      refine ⟨Fin.append g h, fun x => ?_, fun x y hxy => ?_, fun x y => ?_⟩
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) x
        · rw [Fin.append_left]; exact hg a
        · rw [Fin.append_right]; exact (hh b).1
      · revert hxy
        refine Fin.addCases (fun a => ?_) (fun b => ?_) x <;>
          refine Fin.addCases (fun a' => ?_) (fun b' => ?_) y <;> intro hxy <;>
          simp only [Fin.append_left, Fin.append_right]
        · have := Fin.lt_def.1 hxy; rw [cL, cL] at this; exact hgm (Fin.lt_def.2 this)
        · exact ((hh b').2 a).1
        · exfalso; have := Fin.lt_def.1 hxy; rw [cL, cR] at this; have := a'.isLt; omega
        · have := Fin.lt_def.1 hxy; rw [cR, cR] at this; exact hhm (Fin.lt_def.2 (by omega))
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) x <;>
          refine Fin.addCases (fun a' => ?_) (fun b' => ?_) y <;>
          simp only [Fin.append_left, Fin.append_right, eL, eR]
        · constructor
          · intro h1
            rcases lt_trichotomy a a' with h2 | h2 | h2
            · exact absurd (hga h2) (not_lt.2 h1.le)
            · subst h2; exact absurd h1 (lt_irrefl _)
            · have := a.isLt; have := Fin.lt_def.1 h2; omega
          · intro h1
            have h2 : a' < a := Fin.lt_def.2 (by have := a.isLt; have := a'.isLt; omega)
            exact hga h2
        · have h1 := ((hh b').2 a).2; have := a.isLt; exact ⟨fun _ => by omega, fun _ => h1⟩
        · have h1 := ((hh b).2 a').2; have := a'.isLt
          exact ⟨fun h2 => absurd h2 (not_lt.2 h1.le), fun h2 => by omega⟩
        · rw [hhp]; omega

/-- One-line notation of `σ` on `ℕ` (identity beyond `n`). -/
def wσ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ := if h : i < n then σ ⟨i, h⟩ else i

lemma contains_iff_cnS {n m : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Fin m → ℕ) :
    contains σ τ ↔ cnS (pts (wσ σ) n) τ := by
  constructor
  · rintro ⟨f, hf, hp⟩
    refine ⟨fun a => ((f a : ℕ), (σ (f a) : ℕ)), fun a => ⟨(f a).isLt,
      by simp only [wσ, dif_pos (f a).isLt, Fin.eta]⟩,
      fun a b hab => hf hab, fun a b => ?_⟩
    rw [← hp]; rfl
  · rintro ⟨f, hf, hm, hp⟩
    refine ⟨fun a => ⟨(f a).1, (hf a).1⟩, fun a b hab => Fin.lt_def.2 (hm hab), fun a b => ?_⟩
    rw [← hp, (hf a).2, (hf b).2]
    simp only [wσ, dif_pos (hf a).1, dif_pos (hf b).1]; exact Fin.lt_def

lemma contains_iff_cn {n m : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Fin m → ℕ) :
    contains σ τ ↔ cn (wσ σ) n τ := by
  constructor
  · rintro ⟨f, hf, hp⟩
    refine ⟨fun a => f a, fun a b hab => hf hab, fun a => (f a).isLt, fun a b => ?_⟩
    rw [← hp]; simp only [wσ, dif_pos (f a).isLt, dif_pos (f b).isLt, Fin.eta]; exact Fin.lt_def
  · rintro ⟨f, hf, hn, hp⟩
    refine ⟨fun a => ⟨f a, hn a⟩, fun a b hab => Fin.lt_def.2 (hf hab), fun a b => ?_⟩
    rw [← hp]; simp only [wσ, dif_pos (hn a), dif_pos (hn b)]; exact Fin.lt_def

/-- The involution of a forest of size `n`, as a permutation. -/
def fwd (n : ℕ) (F : Fo) (h : F.size = n) : Fin n → Fin n :=
  fun i => ⟨w F i, by have := w_lt F i (by omega); omega⟩

lemma fwd_inv (n : ℕ) (F : Fo) (h : F.size = n) : Function.Involutive (fwd n F h) := by
  intro i; ext; simp [fwd, w_inv F i (by omega)]

noncomputable def permOf (n : ℕ) (F : Fo) (h : F.size = n) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm _ (fwd_inv n F h)

lemma wσ_permOf (n : ℕ) (F : Fo) (h : F.size = n) : ∀ i < n, wσ (permOf n F h) i = w F i := by
  intro i hi; simp [wσ, hi, permOf, fwd]

lemma pts_congr {g g' : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, g i = g' i) : pts g n = pts g' n := by
  ext ⟨x, y⟩; simp only [pts, Set.mem_setOf_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.trans (h x h1)⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.trans (h x h1).symm⟩⟩

lemma cn_congr {g g' : ℕ → ℕ} {n m : ℕ} {τ : Fin m → ℕ} (h : ∀ i < n, g i = g' i) :
    cn g n τ ↔ cn g' n τ := by
  constructor
  · rintro ⟨f, hf, hn, hp⟩; exact ⟨f, hf, hn, fun a b => by rw [← h _ (hn a), ← h _ (hn b)]; exact hp a b⟩
  · rintro ⟨f, hf, hn, hp⟩; exact ⟨f, hf, hn, fun a b => by rw [h _ (hn a), h _ (hn b)]; exact hp a b⟩

open Classical in
/-- Involutions of length `n` avoiding `3412` and containing `[L]` correspond to forests of size
`n` containing `L` (Proposition 2.8 and Lemma 2). -/
lemma count_contains (n : ℕ) (L : List ℕ) (hpos : ∀ l ∈ L, 1 ≤ l) :
    ((univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
        σ * σ = 1 ∧ ¬ contains σ p3412 ∧ contains σ (layered L)).card =
      ((FoC.en n).filter fun F => F.cont L).card := by
  classical
  symm
  refine card_bij (fun F hF => permOf n F ((FoC.mem F n).1 (mem_filter.1 hF).1)) ?_ ?_ ?_
  · intro F hF
    have hs : F.size = n := (FoC.mem F n).1 (mem_filter.1 hF).1
    have hw := wσ_permOf n F hs
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · ext i; simp [permOf, fwd_inv n F hs i]
    · rw [contains_iff_cn, cn_congr hw, ← hs]; exact avoid F
    · rw [contains_iff_cnS, cnS_layered, pts_congr hw, ← hs, lemma2 F hpos]
      exact (mem_filter.1 hF).2
  · intro F hF F' hF' he
    have hs : F.size = n := (FoC.mem F n).1 (mem_filter.1 hF).1
    have hs' : F'.size = n := (FoC.mem F' n).1 (mem_filter.1 hF').1
    apply w_inj (by omega)
    intro i hi
    rw [← wσ_permOf n F hs i (by omega), ← wσ_permOf n F' hs' i (by omega), he]
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    obtain ⟨hinv, hav, hc⟩ := hσ
    have hr : ∀ i < n, wσ σ i < n := fun i hi => by simp [wσ, hi]
    have hii : ∀ i < n, wσ σ (wσ σ i) = i := fun i hi => by
      have := congrArg (fun τ : Equiv.Perm (Fin n) => (τ ⟨i, hi⟩ : ℕ)) hinv
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at this
      simp [wσ, hi, this]
    obtain ⟨F, hs, hw⟩ := w_surj n (wσ σ) hr hii (by rw [← contains_iff_cn]; exact hav)
    refine ⟨F, mem_filter.2 ⟨(FoC.mem F n).2 hs, ?_⟩, ?_⟩
    · rw [← lemma2 F hpos, hs, pts_congr hw, ← cnS_layered, ← contains_iff_cnS]; exact hc
    · ext i
      have := wσ_permOf n F hs i i.isLt
      rw [hw i i.isLt] at this
      simpa [wσ] using this

open Classical in
lemma coeff_V0 (L : List ℕ) (n : ℕ) :
    coeff n (V L 0) = (((FoC.en n).filter fun F => F.cont L).card : ℤ) := by
  have : V L 0 = gf FoC (fun F => F.cont L) := by
    unfold V
    symm
    refine gf_bij FoC (TC 1) _ _ (fun F => (F, ())) ?_ ?_ ?_
    · intro F hF; exact ⟨by simpa [cat] using hF, by simp [TC, Cls.prod, unitC, FoC, Cls.ofSup]⟩
    · intro a b _ _ h; exact (Prod.mk.inj h).1
    · rintro ⟨F, u⟩ hF; exact ⟨F, by simpa [cat] using hF, rfl⟩
  rw [this]; simp [gf]

open Classical in
/-- **Egge's Conjecture 6.10.** For layer sizes `l_1, …, l_m ≥ 1` and any rearrangement
`l'` of them, `|I_n(3412, [l_1, …, l_m])| = |I_n(3412, [l'_1, …, l'_m])|` for every `n`;
that is, `F_{[l_1,…,l_m]}(x)` is symmetric in `l_1, …, l_m`. -/
theorem conjecture_6_10 (L L' : List ℕ) (hp : L.Perm L') (hpos : ∀ l ∈ L, 1 ≤ l) (n : ℕ) :
    ((univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
        σ * σ = 1 ∧ ¬ contains σ p3412 ∧ ¬ contains σ (layered L)).card =
      ((univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
        σ * σ = 1 ∧ ¬ contains σ p3412 ∧ ¬ contains σ (layered L')).card := by
  classical
  have hpos' : ∀ l ∈ L', 1 ≤ l := fun l hl => hpos l (hp.mem_iff.2 hl)
  have hc : ((univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
        σ * σ = 1 ∧ ¬ contains σ p3412 ∧ contains σ (layered L)).card =
      ((univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
        σ * σ = 1 ∧ ¬ contains σ p3412 ∧ contains σ (layered L')).card := by
    rw [count_contains n L hpos, count_contains n L' hpos']
    have := congrArg (coeff n) (V0_perm hp hpos)
    rw [coeff_V0, coeff_V0] at this
    exact_mod_cast this
  have split : ∀ K : List ℕ,
      ((univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
        σ * σ = 1 ∧ ¬ contains σ p3412 ∧ contains σ (layered K)).card +
      ((univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
        σ * σ = 1 ∧ ¬ contains σ p3412 ∧ ¬ contains σ (layered K)).card =
      ((univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
        σ * σ = 1 ∧ ¬ contains σ p3412).card := by
    intro K
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    by_cases h1 : σ * σ = 1 <;> by_cases h2 : contains σ p3412 <;>
      by_cases h3 : contains σ (layered K) <;> simp [h1, h2, h3]
  have e1 := split L
  have e2 := split L'
  omega

end Egge


end EG6

#print axioms Egge.conjecture_6_10
