/-
# Among trees, the path has the fewest alternating labelings
(Ehrenborg–Farjoun, arXiv:0704.1782, Conjecture 5.1)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0.

Main theorem: `TreeEuler.tree_euler_ge_path`. Nothing is assumed.

`Eu T c` counts bijections `V → {0, …, n-1}` in which every vertex with colour `false`
has a smaller label than each of its neighbours (`c` a proper 2-colouring; every tree has one,
and the count is the same for both colourings). The theorem: `Eu T c ≥ Eu (path on n vertices)`,
with equality exactly when `T` is isomorphic to the path.

The proof follows the write-up, in a discrete form: the integrals over [0,1] are replaced by
counts of maps into {0, …, N-1} for large N (alternating maps that are not injective are
negligible), the exchangeability argument is carried out on these counts, and the merge of two
pendant paths is shown to lower the count strictly. The graph theory (two pendant paths at a
vertex of degree at least three, found from the leaves by a degree count; the merged graph is a
tree; a tree with all degrees at most two is the path) is proved here as well.
-/
import Mathlib

section EU1
open Finset

namespace TreeEuler

variable {N : ℕ}

/-- `w : Fin (k+1) → Fin N` is an alternating chain hanging from the root `w 0`: with offset
`o`, the step `i → i+1` goes down when `i + o` is even and up when it is odd. (Offset `0`:
the root is a local maximum.) -/
def altW (o : ℕ) {k : ℕ} (w : Fin (k + 1) → Fin N) : Prop :=
  ∀ i : Fin k, if ((i : ℕ) + o) % 2 = 0 then w i.succ < w i.castSucc else w i.castSucc < w i.succ

instance (o k : ℕ) (w : Fin (k + 1) → Fin N) : Decidable (altW o w) := by
  unfold altW; infer_instance

lemma altW_mod {o k : ℕ} {w : Fin (k + 1) → Fin N} : altW o w ↔ altW (o % 2) w := by
  unfold altW
  refine forall_congr' fun i => ?_
  have : ((i : ℕ) + o) % 2 = ((i : ℕ) + o % 2) % 2 := by omega
  rw [this]

lemma altW_rev {o k : ℕ} {w : Fin (k + 1) → Fin N} :
    altW o (fun i => (w i).rev) ↔ altW (o + 1) w := by
  unfold altW
  refine forall_congr' fun i => ?_
  by_cases h : ((i : ℕ) + o) % 2 = 0
  · have h' : ¬ ((i : ℕ) + (o + 1)) % 2 = 0 := by omega
    rw [if_pos h, if_neg h', Fin.rev_lt_rev]
  · have h' : ((i : ℕ) + (o + 1)) % 2 = 0 := by omega
    rw [if_neg h, if_pos h', Fin.rev_lt_rev]

/-- `F N k x`: the number of alternating chains of length `k` hanging from a local maximum
with value `x`. -/
def F (N k : ℕ) (x : Fin N) : ℕ :=
  (univ.filter fun w : Fin (k + 1) → Fin N => altW 0 w ∧ w 0 = x).card

/-- Chains with any offset are counted by `F`, after reflecting the root value if the offset
is odd. -/
lemma card_altW (o k : ℕ) (x : Fin N) :
    (univ.filter fun w : Fin (k + 1) → Fin N => altW o w ∧ w 0 = x).card =
      F N k (if o % 2 = 0 then x else x.rev) := by
  unfold F
  split_ifs with ho
  · congr 1; ext w; simp only [mem_filter, mem_univ, true_and]
    rw [altW_mod (o := o), ho]
  · have ho1 : o % 2 = 1 := by omega
    refine card_nbij' (fun w i => (w i).rev) (fun w i => (w i).rev) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw ⊢
      refine ⟨?_, by rw [hw.2]⟩
      rw [altW_rev, altW_mod]; rw [altW_mod, ho1] at hw; exact hw.1
    · intro w hw
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw ⊢
      refine ⟨?_, by rw [hw.2, Fin.rev_rev]⟩
      rw [altW_mod, ho1, ← altW_rev]; simpa using hw.1
    · intro w _; funext i; simp
    · intro w _; funext i; simp

/-- Chains of length `a` (root included). -/
def chains (N a : ℕ) : Finset (Fin (a + 1) → Fin N) := univ.filter (altW 0)

/-- The value seen from the end of a chain: `w a` if `a` is even (a maximum), its reflection
if `a` is odd (a minimum). -/
def Yv {a : ℕ} (w : Fin (a + 1) → Fin N) : Fin N :=
  if a % 2 = 0 then w (Fin.last a) else (w (Fin.last a)).rev

/-- Reading a chain backwards (and reflecting, if `a` is odd). -/
def iota {a : ℕ} (w : Fin (a + 1) → Fin N) : Fin (a + 1) → Fin N :=
  fun i => if a % 2 = 0 then w i.rev else (w i.rev).rev

lemma iota_iota {a : ℕ} (w : Fin (a + 1) → Fin N) : iota (iota w) = w := by
  funext i; unfold iota; split_ifs <;> simp

lemma iota_zero {a : ℕ} (w : Fin (a + 1) → Fin N) : iota w 0 = Yv w := by
  unfold iota Yv; simp [Fin.rev_zero]

lemma Yv_iota {a : ℕ} (w : Fin (a + 1) → Fin N) : Yv (iota w) = w 0 := by
  unfold iota Yv; split_ifs <;> simp [Fin.rev_last]

lemma alt_iota {a : ℕ} {w : Fin (a + 1) → Fin N} (h : altW 0 w) : altW 0 (iota w) := by
  intro i
  have hj := h i.rev
  have hval : ((i.rev : Fin a) : ℕ) = a - (i + 1) := Fin.val_rev i
  have := i.isLt
  simp only [iota, Fin.rev_succ, Fin.rev_castSucc, Nat.add_zero] at hj ⊢
  split_ifs at hj ⊢ <;> first | omega | exact hj | (rw [Fin.rev_lt_rev]; exact hj)

/-- **Symmetry.** Reading backwards swaps the root value and the end value. -/
lemma exch (a : ℕ) (φ : Fin N → Fin N → ℤ) :
    ∑ w ∈ chains N a, φ (w 0) (Yv w) = ∑ w ∈ chains N a, φ (Yv w) (w 0) := by
  refine sum_nbij' iota iota ?_ ?_ ?_ ?_ ?_
  · intro w hw; simp only [chains, mem_filter, mem_univ, true_and] at hw ⊢
    exact alt_iota hw
  · intro w hw; simp only [chains, mem_filter, mem_univ, true_and] at hw ⊢
    exact alt_iota hw
  · intro w _; exact iota_iota w
  · intro w _; exact iota_iota w
  · intro w _; rw [iota_zero, Yv_iota]

/-- **Discrete key lemma** (the exchangeability computation). -/
lemma key (a : ℕ) (g : Fin N → ℤ) (s : ℕ) :
    ∑ w ∈ chains N a, (if s < (w 0 : ℕ) then g (w 0) else 0) -
      ∑ w ∈ chains N a, (if s < (w 0 : ℕ) then g (Yv w) else 0) =
    ∑ w ∈ chains N a, (if s < (w 0 : ℕ) ∧ (Yv w : ℕ) ≤ s then g (w 0) - g (Yv w) else 0) := by
  have e1 := exch a (fun x y => if s < (x : ℕ) then g y else 0)
  have e2 := exch a (fun x y => if s < (x : ℕ) ∧ (y : ℕ) ≤ s then g y else 0)
  have split : ∑ w ∈ chains N a,
      (if s < (w 0 : ℕ) ∧ (Yv w : ℕ) ≤ s then g (w 0) - g (Yv w) else 0) =
      ∑ w ∈ chains N a, (if s < (w 0 : ℕ) ∧ (Yv w : ℕ) ≤ s then g (w 0) else 0) -
      ∑ w ∈ chains N a, (if s < (w 0 : ℕ) ∧ (Yv w : ℕ) ≤ s then g (Yv w) else 0) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun w _ => ?_; split_ifs <;> ring
  rw [split, e1, e2, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> first | ring1 | (exfalso; omega)

lemma key_nonneg (a : ℕ) (g : Fin N → ℤ) (hg : Monotone g) (s : ℕ) :
    0 ≤ ∑ w ∈ chains N a,
      (if s < (w 0 : ℕ) ∧ (Yv w : ℕ) ≤ s then g (w 0) - g (Yv w) else 0) := by
  refine sum_nonneg fun w _ => ?_
  split_ifs with h
  · have : Yv w ≤ w 0 := by rw [Fin.le_def]; omega
    have := hg this; linarith
  · exact le_rfl

end TreeEuler
end EU1

section EU2
open Finset

namespace TreeEuler

variable {N : ℕ}

lemma altW_iff {o k : ℕ} {w : Fin (k + 1) → Fin N} : altW o w ↔
    ∀ i (h : i < k), if (i + o) % 2 = 0 then w ⟨i + 1, by omega⟩ < w ⟨i, by omega⟩
      else w ⟨i, by omega⟩ < w ⟨i + 1, by omega⟩ := by
  unfold altW
  constructor
  · intro H i h; exact H ⟨i, h⟩
  · intro H i; exact H i i.isLt

def left (a b : ℕ) (z : Fin (a + b + 1) → Fin N) : Fin (a + 1) → Fin N :=
  fun i => z ⟨i, by omega⟩
def right (a b : ℕ) (z : Fin (a + b + 1) → Fin N) : Fin (b + 1) → Fin N :=
  fun j => z ⟨a + j, by omega⟩
def glue (a b : ℕ) (w : Fin (a + 1) → Fin N) (u : Fin (b + 1) → Fin N) :
    Fin (a + b + 1) → Fin N :=
  fun i => if h : (i : ℕ) ≤ a then w ⟨i, by omega⟩ else u ⟨i - a, by omega⟩

lemma alt_concat {a b : ℕ} (z : Fin (a + b + 1) → Fin N) :
    altW 0 z ↔ altW 0 (left a b z) ∧ altW a (right a b z) := by
  simp only [altW_iff, left, right]
  constructor
  · intro H
    refine ⟨fun i h => H i (by omega), fun j h => ?_⟩
    have := H (a + j) (by omega)
    by_cases hp : (j + a) % 2 = 0
    · rw [if_pos hp]; rw [if_pos (by omega)] at this; exact this
    · rw [if_neg hp]; rw [if_neg (by omega)] at this; exact this
  · rintro ⟨H1, H2⟩ i h
    by_cases hi : i < a
    · exact H1 i hi
    · have := H2 (i - a) (by omega)
      have e1 : z ⟨a + (i - a), by omega⟩ = z ⟨i, by omega⟩ := congrArg z (Fin.ext (by simp; omega))
      have e2 : z ⟨a + (i - a + 1), by omega⟩ = z ⟨i + 1, by omega⟩ :=
        congrArg z (Fin.ext (by simp; omega))
      rw [e1, e2] at this
      by_cases hp : (i + 0) % 2 = 0
      · rw [if_pos hp]; rw [if_pos (by omega)] at this; exact this
      · rw [if_neg hp]; rw [if_neg (by omega)] at this; exact this

lemma left_glue {a b : ℕ} (w : Fin (a + 1) → Fin N) (u : Fin (b + 1) → Fin N) :
    left a b (glue a b w u) = w := by
  funext i; simp only [left, glue]; rw [dif_pos (by have := i.isLt; omega)]

lemma right_glue {a b : ℕ} (w : Fin (a + 1) → Fin N) (u : Fin (b + 1) → Fin N)
    (h : u 0 = w (Fin.last a)) : right a b (glue a b w u) = u := by
  funext j; simp only [right, glue]
  split_ifs with hj
  · have : (j : ℕ) = 0 := by omega
    have hj0 : j = 0 := Fin.ext this
    subst hj0; rw [h]; congr 1
  · congr 1; ext; simp

lemma glue_left_right {a b : ℕ} (z : Fin (a + b + 1) → Fin N) :
    glue a b (left a b z) (right a b z) = z := by
  funext i; simp only [glue, left, right]
  split_ifs with h
  · rfl
  · congr 1; ext; simp; omega

/-- **Concatenation.** A chain of length `a + b` is a chain of length `a` followed by a chain
of length `b` hanging from its end. -/
lemma F_concat (a b : ℕ) (x : Fin N) :
    F N (a + b) x = ∑ w ∈ (chains N a).filter (fun w => w 0 = x), F N b (Yv w) := by
  unfold F
  rw [card_eq_sum_card_fiberwise (f := left a b) (t := (chains N a).filter (fun w => w 0 = x))]
  · refine sum_congr rfl fun w hw => ?_
    simp only [chains, mem_filter, mem_univ, true_and] at hw
    have hY : F N b (Yv w) =
        (univ.filter fun u : Fin (b + 1) → Fin N => altW a u ∧ u 0 = w (Fin.last a)).card := by
      rw [card_altW]; rfl
    unfold F at hY
    rw [hY]
    refine card_nbij' (right a b) (glue a b w) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
      obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
      refine ⟨((alt_concat z).1 hz1).2, ?_⟩
      rw [← hz3]; simp only [right, left]; congr 1
    · intro u hu
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hu ⊢
      refine ⟨⟨(alt_concat _).2 ⟨by rw [left_glue]; exact hw.1, by rw [right_glue w u hu.2]; exact hu.1⟩,
        ?_⟩, left_glue w u⟩
      simp only [glue]; rw [dif_pos (by simp)]; exact hw.2
    · intro z hz
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz
      rw [← hz.2]; exact glue_left_right z
    · intro u hu
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hu
      exact right_glue w u hu.2
  · intro z hz
    simp only [coe_filter, mem_filter, mem_univ, true_and, chains] at hz ⊢
    exact ⟨((alt_concat z).1 hz.1).1, hz.2⟩

lemma F_eq_filter (k : ℕ) (x : Fin N) : F N k x = ((chains N k).filter (fun w => w 0 = x)).card := by
  unfold F chains; rw [filter_filter]

/-- Two pendant chains at a root above `s`. -/
lemma S2_eq (a b s : ℕ) :
    ∑ x : Fin N, (if s < (x : ℕ) then (F N a x : ℤ) * F N b x else 0) =
      ∑ w ∈ chains N a, (if s < (w 0 : ℕ) then (F N b (w 0) : ℤ) else 0) := by
  rw [← sum_fiberwise (chains N a) (fun w => w 0)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl (g := fun _ => if s < (x : ℕ) then (F N b x : ℤ) else 0)
    (fun w hw => by rw [(mem_filter.1 hw).2])]
  rw [sum_const, F_eq_filter a x]; split_ifs <;> simp

/-- One long chain at a root above `s`. -/
lemma S1_eq (a b s : ℕ) :
    ∑ x : Fin N, (if s < (x : ℕ) then (F N (a + b) x : ℤ) else 0) =
      ∑ w ∈ chains N a, (if s < (w 0 : ℕ) then (F N b (Yv w) : ℤ) else 0) := by
  rw [← sum_fiberwise (chains N a) (fun w => w 0)]
  refine sum_congr rfl fun x _ => ?_
  rw [F_concat]; push_cast
  split_ifs with h
  · refine sum_congr rfl fun w hw => ?_; rw [(mem_filter.1 hw).2, if_pos h]
  · symm; refine sum_eq_zero fun w hw => ?_; rw [(mem_filter.1 hw).2, if_neg h]

/-- The difference "two pendant chains minus one long chain", above `s`, is the sum of the
key lemma. -/
lemma diff_eq (a b s : ℕ) :
    ∑ x : Fin N, (if s < (x : ℕ) then (F N a x : ℤ) * F N b x - F N (a + b) x else 0) =
    ∑ w ∈ chains N a, (if s < (w 0 : ℕ) ∧ (Yv w : ℕ) ≤ s then
      (F N b (w 0) : ℤ) - F N b (Yv w) else 0) := by
  rw [← key a (fun y => (F N b y : ℤ)) s, ← S2_eq, ← S1_eq, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_; split_ifs <;> ring

end TreeEuler
end EU2

section EU3
open Finset

namespace TreeEuler

variable {N : ℕ}

/-- Values `l, …, l + m - 1`. -/
def ival (N l m : ℕ) : Finset (Fin N) := univ.filter fun y => l ≤ (y : ℕ) ∧ (y : ℕ) < l + m

lemma card_ival {l m : ℕ} (h : l + m ≤ N) : (ival N l m).card = m := by
  have : (ival N l m).card = (Ico l (l + m)).card := by
    refine card_bij' (fun y _ => (y : ℕ)) (fun v hv => ⟨v, by simp at hv; omega⟩) ?_ ?_ ?_ ?_
    · intro y hy; simp [ival] at hy ⊢; omega
    · intro v hv; simp [ival] at hv ⊢; omega
    · intro y _; rfl
    · intro v _; rfl
  rw [this]; simp

/-- A box of chains: `w i ∈ [lo i, lo i + ln i)` for every `i`. -/
def box (N k : ℕ) (lo ln : ℕ → ℕ) : Finset (Fin (k + 1) → Fin N) :=
  Fintype.piFinset fun i => ival N (lo i) (ln i)

lemma mem_box {k : ℕ} {lo ln : ℕ → ℕ} {w : Fin (k + 1) → Fin N} :
    w ∈ box N k lo ln ↔ ∀ i : Fin (k + 1), lo i ≤ (w i : ℕ) ∧ (w i : ℕ) < lo i + ln i := by
  simp [box, ival]

lemma card_box {k : ℕ} {lo ln : ℕ → ℕ} (h : ∀ i, i < k + 1 → lo i + ln i ≤ N) :
    (box N k lo ln).card = ∏ i : Fin (k + 1), ln i := by
  rw [box, Fintype.card_piFinset]
  exact prod_congr rfl fun i _ => card_ival (h i i.isLt)

lemma alt_update {k : ℕ} {w : Fin (k + 1) → Fin N} {x' : Fin N} (hw : altW 0 w)
    (h : w 0 ≤ x') : altW 0 (Function.update w 0 x') := by
  rw [altW_iff] at *
  intro i hi
  have := hw i hi
  have e1 : Function.update w 0 x' ⟨i + 1, by omega⟩ = w ⟨i + 1, by omega⟩ :=
    Function.update_of_ne (by simp [Fin.ext_iff]) _ _
  by_cases hi0 : i = 0
  · subst hi0
    have e0 : Function.update w 0 x' ⟨0, by omega⟩ = x' := by simp
    rw [e1, e0]; rw [if_pos (by norm_num)] at this ⊢
    exact lt_of_lt_of_le this h
  · have e0 : Function.update w 0 x' ⟨i, by omega⟩ = w ⟨i, by omega⟩ :=
      Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _
    rw [e1, e0]; exact this

lemma F_mono (k : ℕ) {x x' : Fin N} (h : x ≤ x') : F N k x ≤ F N k x' := by
  unfold F
  refine card_le_card_of_injOn (fun w => Function.update w 0 x') ?_ ?_
  · intro w hw
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw ⊢
    exact ⟨alt_update hw.1 (by rw [hw.2]; exact h), by simp⟩
  · intro w hw w' hw' heq
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw hw'
    funext i
    by_cases hi : i = 0
    · rw [hi, hw.2, hw'.2]
    · have := congrFun heq i; simpa [Function.update_apply, hi] using this

/-- Chains from `x'` with first step in `[x' - M, x')` number at least `M ^ b`. -/
lemma F_gap (b M : ℕ) (hb : 1 ≤ b) {x x' : Fin N} (hxx : (x : ℕ) + M ≤ x')
    (hx' : (x' : ℕ) < 10 * M) (hN : 11 * M ≤ N) : F N b x + M ^ b ≤ F N b x' := by
  set lo : ℕ → ℕ := fun i => if i = 0 then x' else if i = 1 then x' - M else
    if i % 2 = 1 then 0 else 10 * M with hlo
  set ln : ℕ → ℕ := fun i => if i = 0 then 1 else M with hln
  set B := box N b lo ln
  set A := univ.filter fun w : Fin (b + 1) → Fin N => altW 0 w ∧ w 0 = x
  set I := A.image fun w => Function.update w 0 x'
  have hI : I.card = F N b x := by
    refine card_image_of_injOn fun w hw w' hw' heq => ?_
    simp only [A, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw hw'
    funext i
    by_cases hi : i = 0
    · rw [hi, hw.2, hw'.2]
    · have := congrFun heq i; simpa [Function.update_apply, hi] using this
  have hB : B.card = M ^ b := by
    rw [card_box (fun i hi => by simp only [hlo, hln]; split_ifs <;> omega), Fin.prod_univ_succ]
    simp [hln]
  have hdisj : Disjoint I B := by
    rw [disjoint_left]
    intro w hwI hwB
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hwI
    simp only [A, mem_filter, mem_univ, true_and] at hv
    have hv1' := (altW_iff.1 hv.1) 0 (by omega)
    rw [if_pos (by norm_num)] at hv1'
    have hv1 : v ⟨1, by omega⟩ < v ⟨0, by omega⟩ := hv1'
    have hv0 : v ⟨0, by omega⟩ = x := hv.2
    have h1 := (mem_box.1 hwB) ⟨1, by omega⟩
    have e1 : Function.update v 0 x' ⟨1, by omega⟩ = v ⟨1, by omega⟩ :=
      Function.update_of_ne (by simp [Fin.ext_iff]) _ _
    rw [e1] at h1
    simp only [hlo, Fin.val_mk] at h1
    norm_num at h1
    rw [Fin.lt_def, hv0] at hv1
    omega
  have hsub : I ∪ B ⊆ univ.filter fun w : Fin (b + 1) → Fin N => altW 0 w ∧ w 0 = x' := by
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
      simp only [A, mem_filter, mem_univ, true_and] at hv ⊢
      exact ⟨alt_update hv.1 (by rw [hv.2, Fin.le_def]; omega), by simp⟩
    · have hm := mem_box.1 hw
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [altW_iff]
        intro i hi
        have h1 := hm ⟨i, by omega⟩
        have h2 := hm ⟨i + 1, by omega⟩
        simp only [hlo, hln, Fin.val_mk] at h1 h2
        rw [Fin.lt_def, Fin.lt_def]
        split_ifs at h1 h2 ⊢ <;> first | omega | contradiction
      · have h0 := hm 0
        simp only [hlo, hln] at h0
        simp at h0
        exact Fin.ext (by omega)
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hI, hB] at this
  unfold F; exact this

/-- **Strict part.** With `N = 12 M` and a threshold `s ∈ [4M, 6M]`, the sum of the key lemma
is at least `M ^ (a + 1 + b)`. -/
lemma dsum_ge (a b M s : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : N = 12 * M) (hs1 : 4 * M ≤ s)
    (hs2 : s ≤ 6 * M) :
    (M : ℤ) ^ (a + 1 + b) ≤ ∑ w ∈ chains N a, (if s < (w 0 : ℕ) ∧ (Yv w : ℕ) ≤ s then
      (F N b (w 0) : ℤ) - F N b (Yv w) else 0) := by
  set lo : ℕ → ℕ := fun i => if i = 0 then 9 * M else if i % 2 = 1 then
    (if a % 2 = 1 then 8 * M else 0) else (if a % 2 = 1 then 9 * M else 2 * M) with hlo
  set B := box N a lo (fun _ => M)
  have hB : B.card = M ^ (a + 1) := by
    rw [card_box (fun i hi => by simp only [hlo]; split_ifs <;> omega)]; simp
  -- facts on the box
  have facts : ∀ w ∈ B, w ∈ chains N a ∧ s < (w 0 : ℕ) ∧ ((Yv w : ℕ) + M ≤ w 0 ∧
      (Yv w : ℕ) ≤ s) ∧ (w 0 : ℕ) < 10 * M := by
    intro w hw
    have hm := mem_box.1 hw
    have h0 := hm 0
    simp only [hlo] at h0; simp at h0
    refine ⟨?_, by omega, ?_, by omega⟩
    · simp only [chains, mem_filter, mem_univ, true_and]
      rw [altW_iff]
      intro i hi
      have h1 := hm ⟨i, by omega⟩
      have h2 := hm ⟨i + 1, by omega⟩
      simp only [hlo, Fin.val_mk] at h1 h2
      rw [Fin.lt_def, Fin.lt_def]
      split_ifs at h1 h2 ⊢ <;> first | omega | contradiction
    · have hl := hm (Fin.last a)
      simp only [hlo, Fin.val_last] at hl
      unfold Yv
      split_ifs at hl ⊢ with h1 h2 h3 <;> (try simp only [Fin.val_rev] at *) <;> first | omega | contradiction
  calc (M : ℤ) ^ (a + 1 + b) = ∑ _w ∈ B, (M : ℤ) ^ b := by
        rw [sum_const, hB, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ w ∈ B, (if s < (w 0 : ℕ) ∧ (Yv w : ℕ) ≤ s then
          (F N b (w 0) : ℤ) - F N b (Yv w) else 0) := by
        refine sum_le_sum fun w hw => ?_
        obtain ⟨_, h1, ⟨h2, h2'⟩, h3⟩ := facts w hw
        rw [if_pos ⟨h1, h2'⟩]
        have := F_gap (N := N) b M hb h2 h3 (by omega)
        push_cast at this ⊢; linarith
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun w hw => (facts w hw).1) fun w _ _ => ?_
        split_ifs with h
        · have := F_mono (N := N) b (x := Yv w) (x' := w 0) (by rw [Fin.le_def]; omega)
          push_cast; linarith [(by exact_mod_cast this : (F N b (Yv w) : ℤ) ≤ F N b (w 0))]
        · exact le_rfl

end TreeEuler
end EU3

section EU4
open Finset

namespace TreeEuler

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `f` is alternating for the graph `G` with the 2-colouring `c`: every vertex of colour
`false` has a smaller value than each of its neighbours. -/
def Alt (G : SimpleGraph V) (c : V → Bool) {N : ℕ} (f : V → Fin N) : Prop :=
  ∀ u w, G.Adj u w → c u = false → f u < f w

/-- Alternating maps into `{0, …, N-1}` (not necessarily injective). -/
noncomputable def Om (G : SimpleGraph V) (c : V → Bool) (N : ℕ) : ℕ :=
  (univ.filter fun f : V → Fin N => Alt G c f).card

/-- **The Euler number** `E(G)`: the number of alternating labelings, i.e. bijections
`V → {0, …, n-1}` (`n = |V|`) that are alternating. -/
noncomputable def Eu (G : SimpleGraph V) (c : V → Bool) : ℕ :=
  (univ.filter fun f : V → Fin (Fintype.card V) => Alt G c f ∧ Function.Injective f).card

/-- Number of increasing maps `Fin n → Fin N` (the binomial coefficient; its value is not needed). -/
noncomputable def K (n N : ℕ) : ℕ := (univ.filter fun e : Fin n → Fin N => StrictMono e).card

/-- Injective alternating maps into `Fin N` are labelings followed by increasing maps. -/
lemma inj_count (G : SimpleGraph V) (c : V → Bool) (N : ℕ) :
    (univ.filter fun f : V → Fin N => Alt G c f ∧ Function.Injective f).card =
      Eu G c * K (Fintype.card V) N := by
  rw [Eu, K, ← card_product]
  symm
  refine card_bij (fun x _ => x.2 ∘ x.1) ?_ ?_ ?_
  · rintro ⟨π, e⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨fun u w huw hc => h3 (h1 u w huw hc), h3.injective.comp h2⟩
  · rintro ⟨π, e⟩ h ⟨π', e'⟩ h' heq
    simp only [mem_product, mem_filter, mem_univ, true_and] at h h'
    simp only at heq
    have bij : ∀ σ : V → Fin (Fintype.card V), Function.Injective σ → Function.Surjective σ :=
      fun σ hσ => ((Fintype.bijective_iff_injective_and_card σ).2 ⟨hσ, by simp⟩).2
    have hr : Set.range e = Set.range e' := by
      rw [← (bij π h.1.2).range_comp e, ← (bij π' h'.1.2).range_comp e', heq]
    have he : e = e' := (StrictMono.range_inj h.2 h'.2).1 hr
    subst he
    have : π = π' := funext fun v => h.2.injective (congrFun heq v)
    rw [this]
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    set S := univ.image f
    have hS : S.card = Fintype.card V := card_image_of_injective _ hf.2
    refine ⟨(fun v => (S.orderIsoOfFin hS).symm ⟨f v, mem_image_of_mem f (mem_univ v)⟩,
      fun i => S.orderEmbOfFin hS i), ?_, ?_⟩
    · simp only [mem_product, mem_filter, mem_univ, true_and]
      refine ⟨⟨fun u w huw hc => ?_, fun u w huw => ?_⟩, (S.orderEmbOfFin hS).strictMono⟩
      · rw [OrderIso.lt_iff_lt]; exact hf.1 u w huw hc
      · have := (S.orderIsoOfFin hS).symm.injective huw
        simp only [Subtype.mk.injEq] at this; exact hf.2 this
    · funext v; simp only [Function.comp]
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

/-- Non-injective maps are few. -/
lemma noninj_card (N : ℕ) :
    (univ.filter fun f : V → Fin N => ¬ Function.Injective f).card ≤
      Fintype.card V ^ 2 * N ^ (Fintype.card V - 1) := by
  have hsub : (univ.filter fun f : V → Fin N => ¬ Function.Injective f) ⊆
      ((univ ×ˢ univ).filter fun p : V × V => p.1 ≠ p.2).biUnion
        (fun p => univ.filter fun f : V → Fin N => f p.1 = f p.2) := by
    intro f hf
    have hf' : ¬ Function.Injective f := (mem_filter.1 hf).2
    unfold Function.Injective at hf'
    push_neg at hf'
    obtain ⟨u, w, h1, h2⟩ := hf'
    simp only [mem_biUnion, mem_filter, mem_product, mem_univ, true_and]
    exact ⟨(u, w), h2, h1⟩
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  have hone : ∀ p ∈ (univ ×ˢ univ).filter (fun p : V × V => p.1 ≠ p.2),
      (univ.filter fun f : V → Fin N => f p.1 = f p.2).card ≤ N ^ (Fintype.card V - 1) := by
    rintro ⟨u, w⟩ hp
    simp only [mem_filter, mem_product, mem_univ, true_and] at hp
    calc _ ≤ (univ : Finset ({x // x ≠ w} → Fin N)).card := by
          refine card_le_card_of_injOn (fun f x => f x) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
          intro f hf g hg heq
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hf hg
          funext x
          by_cases hx : x = w
          · subst hx
            rw [← hf, ← hg]; exact congrFun heq ⟨u, hp⟩
          · exact congrFun heq ⟨x, hx⟩
      _ = N ^ (Fintype.card V - 1) := by
          simp [Fintype.card_subtype_compl]
  refine (sum_le_sum hone).trans ?_
  rw [sum_const, smul_eq_mul]
  apply Nat.mul_le_mul_right
  calc _ ≤ (univ ×ˢ univ : Finset (V × V)).card := card_filter_le _ _
    _ = _ := by rw [card_product, card_univ, sq]

lemma Om_le (G : SimpleGraph V) (c : V → Bool) (N : ℕ) :
    Om G c N ≤ Eu G c * K (Fintype.card V) N + Fintype.card V ^ 2 * N ^ (Fintype.card V - 1) := by
  rw [← inj_count]
  refine le_trans ?_ (Nat.add_le_add_left (noninj_card N) _)
  rw [Om, ← card_union_of_disjoint]
  · apply card_le_card
    intro f hf
    simp only [mem_filter, mem_univ, true_and, mem_union] at hf ⊢
    by_cases h : Function.Injective f
    · exact Or.inl ⟨hf, h⟩
    · exact Or.inr h
  · rw [disjoint_left]; intro f h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2; exact h2 h1.2

lemma Om_ge (G : SimpleGraph V) (c : V → Bool) (N : ℕ) :
    Eu G c * K (Fintype.card V) N ≤ Om G c N := by
  rw [← inj_count, Om]
  exact card_le_card fun f hf => by simp only [mem_filter, mem_univ, true_and] at hf ⊢; exact hf.1

/-- **Comparing Euler numbers through counts.** If for some `N` the counts of alternating
maps differ by more than `n² N^(n-1)`, the Euler numbers are ordered strictly. -/
lemma Eu_lt_of_Om (G H : SimpleGraph V) (c d : V → Bool) (N : ℕ)
    (h : Om H d N + Fintype.card V ^ 2 * N ^ (Fintype.card V - 1) < Om G c N) :
    Eu H d < Eu G c := by
  have h1 := Om_le G c N
  have h2 := Om_ge H d N
  have : Eu H d * K (Fintype.card V) N < Eu G c * K (Fintype.card V) N := by omega
  exact lt_of_mul_lt_mul_right this (Nat.zero_le _)

end TreeEuler
end EU4

section EU5
open Finset

namespace TreeEuler

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex `v = P 0 = Q 0` with two pendant paths `v - P 1 - … - P a` and
`v - Q 1 - … - Q b` (inner vertices of degree 2, ends are leaves), a proper colouring with `v`
of colour `true`, and a third neighbour of `v`. -/
structure Pend (G : SimpleGraph V) (c : V → Bool) (a b : ℕ) (P Q : ℕ → V) : Prop where
  ha : 1 ≤ a
  hb : 1 ≤ b
  PQ0 : P 0 = Q 0
  Pinj : ∀ i j, i ≤ a → j ≤ a → P i = P j → i = j
  Qinj : ∀ i j, i ≤ b → j ≤ b → Q i = Q j → i = j
  PQ : ∀ i j, 1 ≤ i → i ≤ a → 1 ≤ j → j ≤ b → P i ≠ Q j
  Padj : ∀ k, 1 ≤ k → k ≤ a → ∀ x, G.Adj (P k) x ↔ (x = P (k - 1) ∨ (k < a ∧ x = P (k + 1)))
  Qadj : ∀ k, 1 ≤ k → k ≤ b → ∀ x, G.Adj (Q k) x ↔ (x = Q (k - 1) ∨ (k < b ∧ x = Q (k + 1)))
  cv : c (P 0) = true
  proper : ∀ u w, G.Adj u w → c u ≠ c w
  other : ∃ r, G.Adj (P 0) r ∧ (∀ i, 1 ≤ i → i ≤ a → r ≠ P i) ∧ (∀ j, 1 ≤ j → j ≤ b → r ≠ Q j)

namespace Pend

variable {G : SimpleGraph V} {c : V → Bool} {a b : ℕ} {P Q : ℕ → V}

def InP (a : ℕ) (P : ℕ → V) (x : V) : Prop := ∃ i, 1 ≤ i ∧ i ≤ a ∧ x = P i

/-- The rest of the tree (including `v`). -/
def R (a b : ℕ) (P Q : ℕ → V) := {x : V // ¬ InP a P x ∧ ¬ InP b Q x}

noncomputable instance : Fintype (R a b P Q) := by unfold R; infer_instance

/-- The decomposition `rest ⊕ (P-path ⊕ Q-path) → V`. -/
def φ (a b : ℕ) (P Q : ℕ → V) : R a b P Q ⊕ (Fin a ⊕ Fin b) → V
  | Sum.inl r => r.1
  | Sum.inr (Sum.inl i) => P (i + 1)
  | Sum.inr (Sum.inr j) => Q (j + 1)

lemma φ_bij (h : Pend G c a b P Q) : Function.Bijective (φ a b P Q) := by
  constructor
  · rintro (r | i | j) (r' | i' | j') heq <;> simp only [φ] at heq
    · exact congrArg _ (Subtype.ext heq)
    · exact absurd ⟨i' + 1, by omega, by omega, heq⟩ r.2.1
    · exact absurd ⟨j' + 1, by omega, by omega, heq⟩ r.2.2
    · exact absurd ⟨i + 1, by omega, by omega, heq.symm⟩ r'.2.1
    · have := h.Pinj _ _ (by omega) (by omega) heq
      exact congrArg _ (congrArg _ (Fin.ext (by omega)))
    · exact absurd heq (h.PQ _ _ (by omega) (by omega) (by omega) (by omega))
    · exact absurd ⟨j + 1, by omega, by omega, heq.symm⟩ r'.2.2
    · exact absurd heq.symm (h.PQ _ _ (by omega) (by omega) (by omega) (by omega))
    · have := h.Qinj _ _ (by omega) (by omega) heq
      exact congrArg _ (congrArg _ (Fin.ext (by omega)))
  · intro x
    by_cases hP : InP a P x
    · obtain ⟨i, h1, h2, rfl⟩ := hP
      exact ⟨Sum.inr (Sum.inl ⟨i - 1, by omega⟩), by simp only [φ]; congr 1; omega⟩
    · by_cases hQ : InP b Q x
      · obtain ⟨j, h1, h2, rfl⟩ := hQ
        exact ⟨Sum.inr (Sum.inr ⟨j - 1, by omega⟩), by simp only [φ]; congr 1; omega⟩
      · exact ⟨Sum.inl ⟨x, hP, hQ⟩, rfl⟩

noncomputable def eqv (h : Pend G c a b P Q) : R a b P Q ⊕ (Fin a ⊕ Fin b) ≃ V :=
  Equiv.ofBijective _ h.φ_bij

lemma card_V (h : Pend G c a b P Q) :
    Fintype.card V = Fintype.card (R a b P Q) + (a + b) := by
  rw [← Fintype.card_congr h.eqv]; simp

/-- `v` as a vertex of the rest. -/
def v' (h : Pend G c a b P Q) : R a b P Q :=
  ⟨P 0, fun ⟨i, h1, h2, he⟩ => by have := h.Pinj 0 i (by omega) h2 he; omega,
    fun ⟨j, h1, h2, he⟩ => by
      rw [h.PQ0] at he; have := h.Qinj 0 j (by omega) h2 he; omega⟩

lemma colP (h : Pend G c a b P Q) : ∀ k, k ≤ a → c (P k) = decide (k % 2 = 0) := by
  intro k
  induction k with
  | zero => intro _; simpa using h.cv
  | succ k ih =>
    intro hk
    have hadj := (h.Padj (k + 1) (by omega) (by omega) (P k)).2 (Or.inl (by simp))
    have hne := h.proper _ _ hadj
    rw [ih (by omega)] at hne
    by_cases hk2 : k % 2 = 0
    · have : (k + 1) % 2 ≠ 0 := by omega
      simp only [hk2, this, decide_true, decide_false] at hne ⊢
      cases hc : c (P (k + 1)) <;> simp_all
    · have : (k + 1) % 2 = 0 := by omega
      simp only [hk2, this, decide_true, decide_false] at hne ⊢
      cases hc : c (P (k + 1)) <;> simp_all

lemma colQ (h : Pend G c a b P Q) : ∀ k, k ≤ b → c (Q k) = decide (k % 2 = 0) := by
  intro k
  induction k with
  | zero => intro _; rw [← h.PQ0]; simpa using h.cv
  | succ k ih =>
    intro hk
    have hadj := (h.Qadj (k + 1) (by omega) (by omega) (Q k)).2 (Or.inl (by simp))
    have hne := h.proper _ _ hadj
    rw [ih (by omega)] at hne
    by_cases hk2 : k % 2 = 0
    · have : (k + 1) % 2 ≠ 0 := by omega
      simp only [hk2, this, decide_true, decide_false] at hne ⊢
      cases hc : c (Q (k + 1)) <;> simp_all
    · have : (k + 1) % 2 = 0 := by omega
      simp only [hk2, this, decide_true, decide_false] at hne ⊢
      cases hc : c (Q (k + 1)) <;> simp_all

end Pend
end TreeEuler
end EU5

section EU6
open Finset

namespace TreeEuler

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Pend

variable {G : SimpleGraph V} {c : V → Bool} {a b : ℕ} {P Q : ℕ → V}

lemma Pa_ne_Q1 (h : Pend G c a b P Q) : P a ≠ Q 1 :=
  h.PQ a 1 h.ha le_rfl le_rfl h.hb

/-- The merged tree: delete the edge `v - Q 1` and add `P a - Q 1`. -/
def merge (G : SimpleGraph V) (a : ℕ) (P Q : ℕ → V) (hne : P a ≠ Q 1) : SimpleGraph V where
  Adj x y := (G.Adj x y ∧ ¬ ((x = P 0 ∧ y = Q 1) ∨ (x = Q 1 ∧ y = P 0))) ∨
    ((x = P a ∧ y = Q 1) ∨ (x = Q 1 ∧ y = P a))
  symm := ⟨fun x y hxy => by
    rcases hxy with ⟨h1, h2⟩ | h3
    · exact Or.inl ⟨h1.symm, by tauto⟩
    · exact Or.inr (by tauto)⟩
  loopless := ⟨fun x hx => by
    rcases hx with ⟨h1, _⟩ | h3
    · exact G.loopless.irrefl x h1
    · rcases h3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (h1.symm.trans h2)
      · exact hne (h2.symm.trans h1)⟩

/-- The colouring of the merged tree: the moved path is recoloured if `a` is odd. -/
noncomputable def mcol (c : V → Bool) (a b : ℕ) (Q : ℕ → V) (x : V) : Bool :=
  if InP b Q x ∧ a % 2 = 1 then !c x else c x

def AltR (G : SimpleGraph V) (c : V → Bool) (a b : ℕ) (P Q : ℕ → V) {N : ℕ} (f : V → Fin N) :
    Prop :=
  ∀ u w, ¬ InP a P u → ¬ InP b Q u → ¬ InP a P w → ¬ InP b Q w → G.Adj u w → c u = false →
    f u < f w

def wP (a : ℕ) (P : ℕ → V) {N : ℕ} (f : V → Fin N) : Fin (a + 1) → Fin N := fun k => f (P k)
def wQ' (a b : ℕ) (P Q : ℕ → V) {N : ℕ} (f : V → Fin N) : Fin (b + 1) → Fin N :=
  fun k => if (k : ℕ) = 0 then f (P a) else f (Q k)

lemma inP_P (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ a) : InP a P (P k) := ⟨k, h1, h2, rfl⟩

lemma notQ_P (h : Pend G c a b P Q) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ a) : ¬ InP b Q (P k) := by
  rintro ⟨j, hj1, hj2, he⟩; exact h.PQ k j h1 h2 hj1 hj2 he

lemma notP_Q (h : Pend G c a b P Q) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ b) : ¬ InP a P (Q k) := by
  rintro ⟨j, hj1, hj2, he⟩; exact h.PQ j k hj1 hj2 h1 h2 he.symm

lemma v_notP (h : Pend G c a b P Q) : ¬ InP a P (P 0) := (h.v').2.1
lemma v_notQ (h : Pend G c a b P Q) : ¬ InP b Q (P 0) := (h.v').2.2

lemma sd_even (k : ℕ) : decide (k % 2 = 0) = false ↔ k % 2 = 1 := by
  rw [decide_eq_false_iff_not]; omega

/-- Alternation in `G` splits into the rest and the two chains. -/
lemma alt_split (h : Pend G c a b P Q) {N : ℕ} (f : V → Fin N) :
    Alt G c f ↔ AltR G c a b P Q f ∧ altW 0 (wP a P f) ∧ altW 0 (wP b Q f) := by
  constructor
  · intro H
    refine ⟨fun u w _ _ _ _ huw hc => H u w huw hc, ?_, ?_⟩
    · rw [altW_iff]; intro i hi
      have hadj := (h.Padj (i + 1) (by omega) (by omega) (P i)).2 (Or.inl (by simp))
      simp only [wP, Fin.val_mk]
      by_cases hp : (i + 0) % 2 = 0
      · rw [if_pos hp]; refine H _ _ hadj ?_
        rw [h.colP (i + 1) (by omega)]; rw [sd_even]; omega
      · rw [if_neg hp]; refine H _ _ hadj.symm ?_
        rw [h.colP i (by omega)]; rw [sd_even]; omega
    · rw [altW_iff]; intro i hi
      have hadj := (h.Qadj (i + 1) (by omega) (by omega) (Q i)).2 (Or.inl (by simp))
      simp only [wP, Fin.val_mk]
      by_cases hp : (i + 0) % 2 = 0
      · rw [if_pos hp]; refine H _ _ hadj ?_
        rw [h.colQ (i + 1) (by omega)]; rw [sd_even]; omega
      · rw [if_neg hp]; refine H _ _ hadj.symm ?_
        rw [h.colQ i (by omega)]; rw [sd_even]; omega
  · rintro ⟨HR, HP, HQ⟩ u w huw hcu
    rw [altW_iff] at HP HQ
    by_cases hu : InP a P u
    · obtain ⟨k, hk1, hk2, rfl⟩ := hu
      have hk : k % 2 = 1 := by rw [h.colP k hk2] at hcu; simpa using (sd_even k).1 hcu
      rcases (h.Padj k hk1 hk2 w).1 huw with rfl | ⟨hka, rfl⟩
      · have := HP (k - 1) (by omega)
        simp only [wP, Fin.val_mk] at this
        rw [if_pos (by omega)] at this
        rwa [show k - 1 + 1 = k by omega] at this
      · have := HP k hka
        simp only [wP, Fin.val_mk] at this
        rwa [if_neg (by omega)] at this
    by_cases hu' : InP b Q u
    · obtain ⟨k, hk1, hk2, rfl⟩ := hu'
      have hk : k % 2 = 1 := by rw [h.colQ k hk2] at hcu; simpa using (sd_even k).1 hcu
      rcases (h.Qadj k hk1 hk2 w).1 huw with rfl | ⟨hka, rfl⟩
      · have := HQ (k - 1) (by omega)
        simp only [wP, Fin.val_mk] at this
        rw [if_pos (by omega)] at this
        rwa [show k - 1 + 1 = k by omega] at this
      · have := HQ k hka
        simp only [wP, Fin.val_mk] at this
        rwa [if_neg (by omega)] at this
    by_cases hw : InP a P w
    · exfalso
      obtain ⟨k, hk1, hk2, rfl⟩ := hw
      rcases (h.Padj k hk1 hk2 u).1 huw.symm with rfl | ⟨hka, rfl⟩
      · by_cases hk : k = 1
        · subst hk; rw [h.cv] at hcu; exact Bool.noConfusion hcu
        · exact hu ⟨k - 1, by omega, by omega, rfl⟩
      · exact hu ⟨k + 1, by omega, by omega, rfl⟩
    by_cases hw' : InP b Q w
    · exfalso
      obtain ⟨k, hk1, hk2, rfl⟩ := hw'
      rcases (h.Qadj k hk1 hk2 u).1 huw.symm with rfl | ⟨hka, rfl⟩
      · by_cases hk : k = 1
        · subst hk; rw [show Q (1 - 1) = P 0 from h.PQ0.symm, h.cv] at hcu
          exact Bool.noConfusion hcu
        · exact hu' ⟨k - 1, by omega, by omega, rfl⟩
      · exact hu' ⟨k + 1, by omega, by omega, rfl⟩
    exact HR u w hu hu' hw hw' huw hcu

lemma mcol_P (h : Pend G c a b P Q) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ a) :
    mcol c a b Q (P k) = c (P k) := by
  unfold mcol; rw [if_neg (fun hh => h.notQ_P h1 h2 hh.1)]

lemma mcol_v (h : Pend G c a b P Q) : mcol c a b Q (P 0) = true := by
  unfold mcol; rw [if_neg (fun hh => h.v_notQ hh.1)]; exact h.cv

lemma mcol_Q (h : Pend G c a b P Q) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ b) :
    mcol c a b Q (Q k) = decide ((a + k) % 2 = 0) := by
  unfold mcol
  rw [h.colQ k h2]
  by_cases ha : a % 2 = 1
  · rw [if_pos ⟨⟨k, h1, h2, rfl⟩, ha⟩]
    by_cases hk : k % 2 = 0
    · have : ¬ (a + k) % 2 = 0 := by omega
      simp [hk, this]
    · have : (a + k) % 2 = 0 := by omega
      simp [hk, this]
  · rw [if_neg (fun hh => ha hh.2)]
    have : (k % 2 = 0) ↔ ((a + k) % 2 = 0) := by omega
    simp only [this]

lemma mcol_R {x : V} (hx : ¬ InP b Q x) : mcol c a b Q x = c x := by
  unfold mcol; rw [if_neg (fun hh => hx hh.1)]

/-- Alternation in the merged tree splits into the rest, the first chain, and the moved chain
hanging from `P a`. -/
lemma alt_split_merge (h : Pend G c a b P Q) {N : ℕ} (f : V → Fin N) :
    Alt (merge G a P Q h.Pa_ne_Q1) (mcol c a b Q) f ↔
      AltR G c a b P Q f ∧ altW 0 (wP a P f) ∧ altW a (wQ' a b P Q f) := by
  have hQ1P0 : Q 1 ≠ P 0 := by
    rw [h.PQ0]; intro he; have := h.Qinj 1 0 h.hb (by omega) he; omega
  constructor
  · intro H
    refine ⟨fun u w hu hu' hw hw' huw hc => ?_, ?_, ?_⟩
    · refine H u w (Or.inl ⟨huw, ?_⟩) (by rw [mcol_R hu']; exact hc)
      rintro (⟨-, rfl⟩ | ⟨rfl, -⟩)
      · exact hw' ⟨1, le_rfl, h.hb, rfl⟩
      · exact hu' ⟨1, le_rfl, h.hb, rfl⟩
    · rw [altW_iff]; intro i hi
      have hadj := (h.Padj (i + 1) (by omega) (by omega) (P i)).2 (Or.inl (by simp))
      have hadj' : (merge G a P Q h.Pa_ne_Q1).Adj (P (i + 1)) (P i) := by
        refine Or.inl ⟨hadj, ?_⟩
        rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        · have := h.Pinj _ _ (by omega) (by omega) h1; omega
        · exact h.PQ (i + 1) 1 (by omega) (by omega) le_rfl h.hb h1
      simp only [wP, Fin.val_mk]
      by_cases hp : (i + 0) % 2 = 0
      · rw [if_pos hp]; refine H _ _ hadj' ?_
        rw [h.mcol_P (by omega) (by omega), h.colP (i + 1) (by omega)]; rw [sd_even]; omega
      · rw [if_neg hp]; refine H _ _ hadj'.symm ?_
        rw [h.mcol_P (by omega) (by omega), h.colP i (by omega)]; rw [sd_even]; omega
    · rw [altW_iff]; intro i hi
      have e1 : wQ' a b P Q f ⟨i + 1, by omega⟩ = f (Q (i + 1)) := by simp [wQ']
      rw [e1]
      by_cases hi0 : i = 0
      · subst hi0
        have e0 : wQ' a b P Q f ⟨0, by omega⟩ = f (P a) := by simp [wQ']
        rw [e0]
        have hadj' : (merge G a P Q h.Pa_ne_Q1).Adj (Q 1) (P a) := Or.inr (Or.inr ⟨rfl, rfl⟩)
        by_cases hp : (0 + a) % 2 = 0
        · rw [if_pos hp]; refine H _ _ hadj' ?_
          rw [h.mcol_Q le_rfl h.hb, sd_even]; omega
        · rw [if_neg hp]; refine H _ _ hadj'.symm ?_
          rw [h.mcol_P h.ha le_rfl, h.colP a le_rfl, sd_even]; omega
      · have e0 : wQ' a b P Q f ⟨i, by omega⟩ = f (Q i) := by simp [wQ', hi0]
        rw [e0]
        have hadj := (h.Qadj (i + 1) (by omega) (by omega) (Q i)).2 (Or.inl (by simp))
        have hadj' : (merge G a P Q h.Pa_ne_Q1).Adj (Q (i + 1)) (Q i) := by
          refine Or.inl ⟨hadj, ?_⟩
          rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
          · rw [h.PQ0] at h1; have := h.Qinj _ _ (by omega) (by omega) h1; omega
          · have := h.Qinj _ _ (by omega) (by omega) h1; omega
        by_cases hp : (i + a) % 2 = 0
        · rw [if_pos hp]; refine H _ _ hadj' ?_
          rw [h.mcol_Q (by omega) (by omega), sd_even]; omega
        · rw [if_neg hp]; refine H _ _ hadj'.symm ?_
          rw [h.mcol_Q (by omega) (by omega), sd_even]; omega
  · rintro ⟨HR, HP, HQ⟩ u w huw hcu
    rw [altW_iff] at HP HQ
    rcases huw with ⟨huw, hex⟩ | hnew
    · by_cases hu : InP a P u
      · obtain ⟨k, hk1, hk2, rfl⟩ := hu
        rw [h.mcol_P hk1 hk2] at hcu
        have hk : k % 2 = 1 := by rw [h.colP k hk2] at hcu; simpa using (sd_even k).1 hcu
        rcases (h.Padj k hk1 hk2 w).1 huw with rfl | ⟨hka, rfl⟩
        · have := HP (k - 1) (by omega)
          simp only [wP, Fin.val_mk] at this
          rw [if_pos (by omega)] at this
          rwa [show k - 1 + 1 = k by omega] at this
        · have := HP k hka
          simp only [wP, Fin.val_mk] at this
          rwa [if_neg (by omega)] at this
      by_cases hu' : InP b Q u
      · obtain ⟨k, hk1, hk2, rfl⟩ := hu'
        rw [h.mcol_Q hk1 hk2] at hcu
        have hk : (a + k) % 2 = 1 := by simpa using (sd_even _).1 hcu
        rcases (h.Qadj k hk1 hk2 w).1 huw with rfl | ⟨hka, rfl⟩
        · by_cases hk1' : k = 1
          · subst hk1'; exact absurd (Or.inr ⟨rfl, h.PQ0.symm⟩) hex
          · have := HQ (k - 1) (by omega)
            simp only [wQ', Fin.val_mk] at this
            rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)] at this
            rwa [show k - 1 + 1 = k by omega] at this
        · have := HQ k hka
          simp only [wQ', Fin.val_mk] at this
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
          exact this
      by_cases hw : InP a P w
      · exfalso
        obtain ⟨k, hk1, hk2, rfl⟩ := hw
        rcases (h.Padj k hk1 hk2 u).1 huw.symm with rfl | ⟨hka, rfl⟩
        · by_cases hk : k = 1
          · subst hk; rw [h.mcol_v] at hcu; exact Bool.noConfusion hcu
          · exact hu ⟨k - 1, by omega, by omega, rfl⟩
        · exact hu ⟨k + 1, by omega, by omega, rfl⟩
      by_cases hw' : InP b Q w
      · exfalso
        obtain ⟨k, hk1, hk2, rfl⟩ := hw'
        rcases (h.Qadj k hk1 hk2 u).1 huw.symm with rfl | ⟨hka, rfl⟩
        · by_cases hk : k = 1
          · subst hk; exact hex (Or.inl ⟨h.PQ0.symm, rfl⟩)
          · exact hu' ⟨k - 1, by omega, by omega, rfl⟩
        · exact hu' ⟨k + 1, by omega, by omega, rfl⟩
      exact HR u w hu hu' hw hw' huw (by have e := mcol_R (c := c) (a := a) hu'; rw [e] at hcu; exact hcu)
    · rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h.mcol_P h.ha le_rfl, h.colP a le_rfl] at hcu
        have ha2 : a % 2 = 1 := (sd_even a).1 hcu
        have := HQ 0 h.hb
        have hb1 := h.hb
        have e0 : wQ' a b P Q f ⟨0, by omega⟩ = f (P a) := by simp [wQ']
        have e1 : wQ' a b P Q f ⟨0 + 1, by omega⟩ = f (Q 1) := by simp [wQ']
        rw [e0, e1, if_neg (show ¬ ((0 + a) % 2 = 0) by omega)] at this
        exact this
      · rw [h.mcol_Q le_rfl h.hb] at hcu
        have ha2 : (a + 1) % 2 = 1 := (sd_even _).1 hcu
        have := HQ 0 h.hb
        have hb1 := h.hb
        have e0 : wQ' a b P Q f ⟨0, by omega⟩ = f (P a) := by simp [wQ']
        have e1 : wQ' a b P Q f ⟨0 + 1, by omega⟩ = f (Q 1) := by simp [wQ']
        rw [e0, e1, if_pos (show (0 + a) % 2 = 0 by omega)] at this
        exact this

end Pend
end TreeEuler
end EU6

section EU7
open Finset

namespace TreeEuler

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Pend

variable {G : SimpleGraph V} {c : V → Bool} {a b : ℕ} {P Q : ℕ → V}

/-- Maps on `V` = maps on the rest × maps on the two paths. -/
noncomputable def Ψ (h : Pend G c a b P Q) (N : ℕ) :
    (R a b P Q → Fin N) × ((Fin a → Fin N) × (Fin b → Fin N)) ≃ (V → Fin N) where
  toFun t x := Sum.elim t.1 (Sum.elim t.2.1 t.2.2) (h.eqv.symm x)
  invFun f := (fun r => f r.1, fun i => f (P (i + 1)), fun j => f (Q (j + 1)))
  left_inv t := by
    obtain ⟨g, pp, qq⟩ := t
    simp only [Prod.mk.injEq]
    refine ⟨funext fun r => ?_, funext fun i => ?_, funext fun j => ?_⟩
    · show Sum.elim g _ (h.eqv.symm (h.eqv (Sum.inl r))) = g r
      rw [Equiv.symm_apply_apply]; rfl
    · show Sum.elim g _ (h.eqv.symm (h.eqv (Sum.inr (Sum.inl i)))) = pp i
      rw [Equiv.symm_apply_apply]; rfl
    · show Sum.elim g _ (h.eqv.symm (h.eqv (Sum.inr (Sum.inr j)))) = qq j
      rw [Equiv.symm_apply_apply]; rfl
  right_inv f := by
    funext x
    obtain ⟨y, rfl⟩ := h.eqv.surjective x
    simp only [Equiv.symm_apply_apply]
    rcases y with r | i | j <;> rfl

lemma Ψ_eqv (h : Pend G c a b P Q) {N : ℕ} (t) (y : R a b P Q ⊕ (Fin a ⊕ Fin b)) :
    h.Ψ N t (h.eqv y) = Sum.elim t.1 (Sum.elim t.2.1 t.2.2) y := by
  show Sum.elim _ _ (h.eqv.symm (h.eqv y)) = _
  rw [Equiv.symm_apply_apply]

lemma Ψ_v (h : Pend G c a b P Q) {N : ℕ} (t) : h.Ψ N t (P 0) = t.1 h.v' :=
  h.Ψ_eqv t (Sum.inl h.v')
lemma Ψ_P (h : Pend G c a b P Q) {N : ℕ} (t) (i : Fin a) : h.Ψ N t (P (i + 1)) = t.2.1 i :=
  h.Ψ_eqv t (Sum.inr (Sum.inl i))
lemma Ψ_Q (h : Pend G c a b P Q) {N : ℕ} (t) (j : Fin b) : h.Ψ N t (Q (j + 1)) = t.2.2 j :=
  h.Ψ_eqv t (Sum.inr (Sum.inr j))
lemma Ψ_R (h : Pend G c a b P Q) {N : ℕ} (t) (r : R a b P Q) : h.Ψ N t r.1 = t.1 r :=
  h.Ψ_eqv t (Sum.inl r)

def AltR' (G : SimpleGraph V) (c : V → Bool) {N : ℕ} (g : R a b P Q → Fin N) : Prop :=
  ∀ u w : R a b P Q, G.Adj u.1 w.1 → c u.1 = false → g u < g w

lemma altR_Ψ (h : Pend G c a b P Q) {N : ℕ} (t) :
    AltR G c a b P Q (h.Ψ N t) ↔ AltR' (a := a) (b := b) (P := P) (Q := Q) G c t.1 := by
  constructor
  · intro H u w huw hc
    have := H u.1 w.1 u.2.1 u.2.2 w.2.1 w.2.2 huw hc
    rwa [h.Ψ_R, h.Ψ_R] at this
  · intro H u w hu hu' hw hw' huw hc
    have := H ⟨u, hu, hu'⟩ ⟨w, hw, hw'⟩ huw hc
    rwa [← h.Ψ_R t ⟨u, hu, hu'⟩, ← h.Ψ_R t ⟨w, hw, hw'⟩] at this

lemma wP_Ψ (h : Pend G c a b P Q) {N : ℕ} (t) :
    wP a P (h.Ψ N t) = Fin.cons (t.1 h.v') t.2.1 := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [wP, Fin.cons_zero, Fin.val_zero]; exact h.Ψ_v t
  · simp only [wP, Fin.cons_succ, Fin.val_succ]; exact h.Ψ_P t i

lemma wQ_Ψ (h : Pend G c a b P Q) {N : ℕ} (t) :
    wP b Q (h.Ψ N t) = Fin.cons (t.1 h.v') t.2.2 := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [wP, Fin.cons_zero, Fin.val_zero]; rw [← h.PQ0]; exact h.Ψ_v t
  · simp only [wP, Fin.cons_succ, Fin.val_succ]; exact h.Ψ_Q t i

lemma wQ'_Ψ (h : Pend G c a b P Q) {N : ℕ} (t) :
    wQ' a b P Q (h.Ψ N t) = Fin.cons ((Fin.cons (t.1 h.v') t.2.1 : Fin (a + 1) → Fin N)
      (Fin.last a)) t.2.2 := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [wQ', Fin.cons_zero, Fin.val_zero, if_true]
    rw [← wP_Ψ h t]; rfl
  · simp only [wQ', Fin.cons_succ, Fin.val_succ]
    rw [if_neg (by omega)]; exact h.Ψ_Q t i

/-- Summing over the tail of a chain with a fixed root. -/
lemma cons_sum {N : ℕ} (k : ℕ) (x : Fin N) (φ : (Fin (k + 1) → Fin N) → ℤ) :
    ∑ pp : Fin k → Fin N, φ (Fin.cons x pp) =
      ∑ w ∈ univ.filter (fun w : Fin (k + 1) → Fin N => w 0 = x), φ w := by
  refine sum_nbij' (fun pp => Fin.cons x pp) (fun w => Fin.tail w) ?_ ?_ ?_ ?_ ?_
  · intro pp _; simp
  · intro w _; exact mem_univ _
  · intro pp _; simp
  · intro w hw; have hw' : w 0 = x := (mem_filter.1 hw).2
    rw [← hw']; exact Fin.cons_self_tail w
  · intro pp _; rfl

lemma count_P {N : ℕ} (k : ℕ) (x : Fin N) :
    ∑ pp : Fin k → Fin N, (if altW 0 (Fin.cons x pp : Fin (k + 1) → Fin N) then (1 : ℤ) else 0) =
      F N k x := by
  rw [cons_sum k x (fun w => if altW 0 w then (1 : ℤ) else 0), ← sum_filter, F]
  push_cast
  rw [sum_const, nsmul_eq_mul, mul_one, filter_filter]
  congr 2; ext w; simp [and_comm]

lemma count_Q' {N : ℕ} (a b : ℕ) (x : Fin N) :
    ∑ pp : Fin a → Fin N, ∑ qq : Fin b → Fin N,
      (if altW 0 (Fin.cons x pp : Fin (a + 1) → Fin N) ∧
        altW a (Fin.cons ((Fin.cons x pp : Fin (a + 1) → Fin N) (Fin.last a)) qq :
          Fin (b + 1) → Fin N) then (1 : ℤ) else 0) = F N (a + b) x := by
  rw [F_concat]
  push_cast
  have inner : ∀ z : Fin N, ∑ qq : Fin b → Fin N,
      (if altW a (Fin.cons z qq : Fin (b + 1) → Fin N) then (1 : ℤ) else 0) =
        F N b (if a % 2 = 0 then z else z.rev) := by
    intro z
    rw [cons_sum b z (fun w => if altW a w then (1 : ℤ) else 0), ← sum_filter, ← card_altW]
    push_cast
    rw [sum_const, nsmul_eq_mul, mul_one, filter_filter]
    congr 2; ext w; simp [and_comm]
  have step : ∀ pp : Fin a → Fin N, ∑ qq : Fin b → Fin N,
      (if altW 0 (Fin.cons x pp : Fin (a + 1) → Fin N) ∧
        altW a (Fin.cons ((Fin.cons x pp : Fin (a + 1) → Fin N) (Fin.last a)) qq :
          Fin (b + 1) → Fin N) then (1 : ℤ) else 0) =
      if altW 0 (Fin.cons x pp : Fin (a + 1) → Fin N) then
        (F N b (Yv (Fin.cons x pp : Fin (a + 1) → Fin N)) : ℤ) else 0 := by
    intro pp
    split_ifs with hp
    · unfold Yv; rw [← inner]; refine sum_congr rfl fun qq _ => ?_
      simp only [hp, true_and]
    · exact sum_eq_zero fun qq _ => by simp [hp]
  rw [sum_congr rfl fun pp _ => step pp]
  rw [cons_sum a x (fun w => if altW 0 w then (F N b (Yv w) : ℤ) else 0), ← sum_filter,
    filter_filter]
  unfold chains; rw [filter_filter]
  congr 1; ext w; simp [and_comm]

end Pend
end TreeEuler
end EU7

section EU8
open Finset

namespace TreeEuler

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Pend

variable {G : SimpleGraph V} {c : V → Bool} {a b : ℕ} {P Q : ℕ → V}

lemma Om_eq_sum (G' : SimpleGraph V) (c' : V → Bool) (N : ℕ) :
    (Om G' c' N : ℤ) = ∑ f : V → Fin N, (if Alt G' c' f then (1 : ℤ) else 0) := by
  rw [Om, card_filter]; push_cast; rfl

lemma ite3 (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] :
    (if A ∧ B ∧ C then (1 : ℤ) else 0) =
      (if A then 1 else 0) * ((if B then 1 else 0) * (if C then 1 else 0)) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC]

lemma ite2 (A B : Prop) [Decidable A] [Decidable B] :
    (if A ∧ B then (1 : ℤ) else 0) = (if A then 1 else 0) * (if B then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

/-- Counting alternating maps of `G`: the rest, times the two chains. -/
lemma Om_G (h : Pend G c a b P Q) (N : ℕ) :
    (Om G c N : ℤ) = ∑ g : R a b P Q → Fin N, (if AltR' (a := a) (b := b) (P := P) (Q := Q) G c g
      then (F N a (g h.v') : ℤ) * F N b (g h.v') else 0) := by
  rw [Om_eq_sum, ← Equiv.sum_comp (h.Ψ N), Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [h.alt_split, h.altR_Ψ, h.wP_Ψ, h.wQ_Ψ, ite3]
  rw [← count_P a (g h.v'), ← count_P b (g h.v'), sum_mul_sum]
  split_ifs with hg
  · simp only [one_mul]
  · simp only [zero_mul, sum_const_zero]

/-- Counting alternating maps of the merged tree: the rest, times one long chain. -/
lemma Om_G' (h : Pend G c a b P Q) (N : ℕ) :
    (Om (merge G a P Q h.Pa_ne_Q1) (mcol c a b Q) N : ℤ) =
      ∑ g : R a b P Q → Fin N, (if AltR' (a := a) (b := b) (P := P) (Q := Q) G c g
        then (F N (a + b) (g h.v') : ℤ) else 0) := by
  rw [Om_eq_sum, ← Equiv.sum_comp (h.Ψ N), Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [h.alt_split_merge, h.altR_Ψ, h.wP_Ψ, h.wQ'_Ψ]
  rw [← count_Q' a b (g h.v')]
  split_ifs with hg
  · simp only [hg, true_and]
  · simp [hg]

/-- The rest without `v`. -/
def R0 (h : Pend G c a b P Q) := {r : R a b P Q // r ≠ h.v'}

noncomputable instance (h : Pend G c a b P Q) : Fintype h.R0 := by unfold R0; infer_instance

noncomputable def gl (h : Pend G c a b P Q) {N : ℕ} (x : Fin N) (k : h.R0 → Fin N) : R a b P Q → Fin N :=
  fun r => if hr : r = h.v' then x else k ⟨r, hr⟩

noncomputable def splitE (h : Pend G c a b P Q) (N : ℕ) : Fin N × (h.R0 → Fin N) ≃ (R a b P Q → Fin N) where
  toFun p := h.gl p.1 p.2
  invFun g := (g h.v', fun r => g r.1)
  left_inv p := by
    obtain ⟨x, k⟩ := p
    refine Prod.ext ?_ ?_
    · simp [gl]
    · funext r
      show (if hr : r.1 = h.v' then x else k ⟨r.1, hr⟩) = k r
      rw [dif_neg r.2]; rfl
  right_inv g := by
    funext r; simp only [gl]; split_ifs with hr
    · rw [hr]
    · rfl

lemma splitE_apply (h : Pend G c a b P Q) {N : ℕ} (x : Fin N) (k : h.R0 → Fin N) :
    h.splitE N (x, k) = h.gl x k := rfl

def AltR0 (h : Pend G c a b P Q) {N : ℕ} (k : h.R0 → Fin N) : Prop :=
  ∀ u w : h.R0, G.Adj u.1.1 w.1.1 → c u.1.1 = false → k u < k w

/-- Neighbours of `v` in the rest. -/
noncomputable def nb (h : Pend G c a b P Q) : Finset h.R0 := univ.filter fun r => G.Adj (P 0) r.1.1

lemma nb_nonempty (h : Pend G c a b P Q) : h.nb.Nonempty := by
  obtain ⟨r, hr, hP, hQ⟩ := h.other
  have hR : ¬ InP a P r ∧ ¬ InP b Q r :=
    ⟨fun ⟨i, h1, h2, he⟩ => hP i h1 h2 he, fun ⟨j, h1, h2, he⟩ => hQ j h1 h2 he⟩
  have hne : (⟨r, hR⟩ : R a b P Q) ≠ h.v' := fun he => by
    have : r = P 0 := congrArg Subtype.val he
    rw [this] at hr; exact G.loopless.irrefl _ hr
  exact ⟨⟨⟨r, hR⟩, hne⟩, mem_filter.2 ⟨mem_univ _, hr⟩⟩

noncomputable def mx (h : Pend G c a b P Q) {N : ℕ} (k : h.R0 → Fin N) : ℕ :=
  h.nb.sup' h.nb_nonempty fun r => (k r : ℕ)

lemma altR'_gl (h : Pend G c a b P Q) {N : ℕ} (x : Fin N) (k : h.R0 → Fin N) :
    AltR' (a := a) (b := b) (P := P) (Q := Q) G c (h.gl x k) ↔ h.AltR0 k ∧ h.mx k < x := by
  rw [mx, sup'_lt_iff]
  constructor
  · intro H
    refine ⟨fun u w huw hc => ?_, fun r hr => ?_⟩
    · have := H u.1 w.1 huw hc
      simp only [gl, dif_neg u.2, dif_neg w.2] at this; exact this
    · have hr' : G.Adj (P 0) r.1.1 := (mem_filter.1 hr).2
      have hcr : c r.1.1 = false := by
        have := h.proper _ _ hr'; rw [h.cv] at this; cases hh : c r.1.1 <;> simp_all
      have := H r.1 h.v' hr'.symm hcr
      simp only [gl, dif_neg r.2, dif_pos rfl] at this
      exact this
  · rintro ⟨H1, H2⟩ u w huw hc
    by_cases hu : u = h.v'
    · subst hu; exact absurd hc (by rw [show (h.v').1 = P 0 from rfl, h.cv]; simp)
    by_cases hw : w = h.v'
    · subst hw
      have := H2 ⟨u, hu⟩ (mem_filter.2 ⟨mem_univ _, huw.symm⟩)
      simp only [gl, dif_neg hu, dif_pos rfl]; exact this
    · have := H1 ⟨u, hu⟩ ⟨w, hw⟩ huw hc
      simp only [gl, dif_neg hu, dif_neg hw]; exact this

/-- The difference of the counts, as a sum of the key-lemma sums. -/
lemma Om_diff (h : Pend G c a b P Q) (N : ℕ) :
    (Om G c N : ℤ) - Om (merge G a P Q h.Pa_ne_Q1) (mcol c a b Q) N =
      ∑ k : h.R0 → Fin N, (if h.AltR0 k then ∑ x : Fin N, (if h.mx k < (x : ℕ) then
        (F N a x : ℤ) * F N b x - F N (a + b) x else 0) else 0) := by
  rw [Om_G h, Om_G' h, ← sum_sub_distrib, ← Equiv.sum_comp (h.splitE N), Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hv : ∀ x : Fin N, h.gl x k h.v' = x := fun x => by simp [gl]
  simp only [splitE_apply, h.altR'_gl, hv]
  split_ifs with hk
  · refine sum_congr rfl fun x _ => ?_; simp only [hk, true_and]; split_ifs <;> ring
  · refine sum_eq_zero fun x _ => ?_; simp [hk]

/-- **Merge step.** Merging the two pendant paths strictly lowers the Euler number. -/
theorem merge_lt (h : Pend G c a b P Q) :
    Eu (merge G a P Q h.Pa_ne_Q1) (mcol c a b Q) < Eu G c := by
  set n := Fintype.card V with hn
  set M := n ^ 2 * 12 ^ n + 1 with hM
  set N := 12 * M with hNdef
  have hcard := h.card_V
  have hR1 : 1 ≤ Fintype.card (R a b P Q) := Fintype.card_pos_iff.2 ⟨h.v'⟩
  have hR0 : Fintype.card h.R0 = Fintype.card (R a b P Q) - 1 := by
    unfold R0; rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  -- lower bound on the difference
  set lo : h.R0 → ℕ := fun r => if c r.1.1 then 5 * M else 4 * M with hlo
  set B := Fintype.piFinset fun r : h.R0 => ival N (lo r) M
  have hB : B.card = M ^ (Fintype.card (R a b P Q) - 1) := by
    rw [Fintype.card_piFinset, prod_congr rfl (fun r _ => card_ival (N := N)
      (by simp only [hlo, hNdef]; split_ifs <;> omega)), prod_const, card_univ, hR0]
  have hBfacts : ∀ k ∈ B, h.AltR0 k ∧ 4 * M ≤ h.mx k ∧ h.mx k ≤ 6 * M := by
    intro k hk
    have hm : ∀ r, lo r ≤ (k r : ℕ) ∧ (k r : ℕ) < lo r + M := by
      intro r; have := Fintype.mem_piFinset.1 hk r; simpa [ival] using this
    refine ⟨fun u w huw hc => ?_, ?_, ?_⟩
    · have hcw : c w.1.1 = true := by
        have := h.proper _ _ huw; rw [hc] at this; cases hh : c w.1.1 <;> simp_all
      have h1 := hm u; have h2 := hm w
      simp only [hlo, hc, hcw] at h1 h2
      rw [Fin.lt_def]; simp at h1 h2; omega
    · obtain ⟨r, hr⟩ := h.nb_nonempty
      have hcr : c r.1.1 = false := by
        have := h.proper _ _ (mem_filter.1 hr).2; rw [h.cv] at this
        cases hh : c r.1.1 <;> simp_all
      have h1 := hm r; simp only [hlo, hcr] at h1; simp at h1
      exact le_trans (by omega) (le_sup' (fun r => (k r : ℕ)) hr)
    · refine sup'_le _ _ fun r hr => ?_
      have hcr : c r.1.1 = false := by
        have := h.proper _ _ (mem_filter.1 hr).2; rw [h.cv] at this
        cases hh : c r.1.1 <;> simp_all
      have h1 := hm r; simp only [hlo, hcr] at h1; simp at h1; omega
  have hDS : ∀ s, 0 ≤ ∑ x : Fin N, (if s < (x : ℕ) then
      (F N a x : ℤ) * F N b x - F N (a + b) x else 0) := fun s => by
    rw [diff_eq]; exact key_nonneg a (fun y => (F N b y : ℤ)) (fun x y hxy => by simp only; exact_mod_cast F_mono (N := N) b hxy) s
  have hdiff : (M : ℤ) ^ n ≤ (Om G c N : ℤ) - Om (merge G a P Q h.Pa_ne_Q1) (mcol c a b Q) N := by
    rw [Om_diff h N]
    calc (M : ℤ) ^ n = ∑ _k ∈ B, (M : ℤ) ^ (a + 1 + b) := by
          rw [sum_const, hB, nsmul_eq_mul]; push_cast; rw [← pow_add]; congr 1; omega
      _ ≤ ∑ k ∈ B, (if h.AltR0 k then ∑ x : Fin N, (if h.mx k < (x : ℕ) then
            (F N a x : ℤ) * F N b x - F N (a + b) x else 0) else 0) := by
          refine sum_le_sum fun k hk => ?_
          obtain ⟨h1, h2, h3⟩ := hBfacts k hk
          rw [if_pos h1, diff_eq]
          exact dsum_ge a b M _ h.ha h.hb rfl h2 h3
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => ?_
          split_ifs
          · exact hDS _
          · exact le_rfl
  have hn1 : 1 ≤ n := by omega
  have hbig : n ^ 2 * N ^ (n - 1) < M ^ n := by
    have e1 : M ^ n = M * M ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    have e2 : N ^ (n - 1) = 12 ^ (n - 1) * M ^ (n - 1) := by rw [hNdef, mul_pow]
    rw [e1, e2, ← mul_assoc]
    have hpos : 0 < M ^ (n - 1) := pow_pos (by omega) _
    have : n ^ 2 * 12 ^ (n - 1) < M := by
      have : 12 ^ (n - 1) ≤ 12 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul_left (n ^ 2) this
      omega
    exact Nat.mul_lt_mul_of_pos_right this hpos
  apply Eu_lt_of_Om G _ c _ N
  have : ((Om (merge G a P Q h.Pa_ne_Q1) (mcol c a b Q) N + n ^ 2 * N ^ (n - 1) : ℕ) : ℤ) <
      Om G c N := by
    push_cast
    have : ((n ^ 2 * N ^ (n - 1) : ℕ) : ℤ) < (M : ℤ) ^ n := by exact_mod_cast hbig
    push_cast at this
    linarith
  exact_mod_cast this

end Pend
end TreeEuler
end EU8

section EU9
open Finset

namespace TreeEuler

open Classical

/-- Proper 2-colouring. -/
def Proper {V : Type*} (G : SimpleGraph V) (c : V → Bool) : Prop := ∀ u w, G.Adj u w → c u ≠ c w

/-- Injective alternating maps into `Fin N`. -/
noncomputable def injc {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Bool) (N : ℕ) : ℕ :=
  (univ.filter fun f : V → Fin N => Alt G c f ∧ Function.Injective f).card

lemma Eu_eq_injc {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : V → Bool) :
    Eu G c = injc G c (Fintype.card V) := by
  unfold Eu injc; convert rfl

/-- Swapping the two colour classes does not change the Euler number. -/
lemma Eu_not {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : V → Bool)
    (hc : Proper G c) : Eu G (fun x => !c x) = Eu G c := by
  unfold Eu
  refine card_nbij' (fun f x => (f x).rev) (fun f x => (f x).rev) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hf ⊢
    refine ⟨fun u w huw hcu => ?_, fun x y hxy => hf.2 (Fin.rev_injective hxy)⟩
    have := hc u w huw; rw [Fin.rev_lt_rev]; apply hf.1 w u huw.symm
    revert hcu this; cases h1 : c u <;> cases h2 : c w <;> simp [h1, h2]
  · intro f hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hf ⊢
    refine ⟨fun u w huw hcu => ?_, fun x y hxy => hf.2 (Fin.rev_injective hxy)⟩
    have := hc u w huw; rw [Fin.rev_lt_rev]; apply hf.1 w u huw.symm
    revert hcu this; cases h1 : c u <;> cases h2 : c w <;> simp [h1, h2]
  · intro f _; funext x; simp
  · intro f _; funext x; simp

/-- Two proper colourings of a connected graph agree or are opposite. -/
lemma proper_unique {V : Type*} (G : SimpleGraph V) (hG : G.Connected) (c d : V → Bool)
    (hc : Proper G c) (hd : Proper G d) : d = c ∨ d = fun x => !c x := by
  obtain ⟨x0⟩ := hG.nonempty
  have key : ∀ x, (c x == d x) = (c x0 == d x0) := by
    intro x
    obtain ⟨p⟩ := hG.preconnected x x0
    induction p with
    | nil => rfl
    | @cons u w y huw p ih =>
      rw [← ih]
      have h1 := hc u w huw; have h2 := hd u w huw
      cases h3 : c u <;> cases h4 : d u <;> cases h5 : c w <;> cases h6 : d w <;> simp_all
  by_cases h0 : c x0 = d x0
  · left; funext x; have := key x; rw [h0] at this; simp at this
    cases h1 : c x <;> cases h2 : d x <;> simp_all
  · right; funext x; have := key x
    cases h1 : c x <;> cases h2 : d x <;> cases h3 : c x0 <;> cases h4 : d x0 <;> simp_all

/-- Graph isomorphisms preserve the counts. -/
lemma injc_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : V → Bool) (N : ℕ) : injc H (fun y => c (e.symm y)) N = injc G c N := by
  unfold injc
  refine card_nbij' (fun g => g ∘ e) (fun f => f ∘ e.symm) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg ⊢
    refine ⟨fun u w huw hcu => ?_, hg.2.comp e.injective⟩
    exact hg.1 (e u) (e w) (e.map_adj_iff.2 huw) (by simpa using hcu)
  · intro f hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hf ⊢
    refine ⟨fun u w huw hcu => ?_, hf.2.comp e.symm.injective⟩
    exact hf.1 _ _ (e.symm.map_adj_iff.2 huw) hcu
  · intro g _; funext y; simp
  · intro f _; funext x; simp

lemma Eu_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (c : V → Bool) :
    Eu H (fun y => c (e.symm y)) = Eu G c := by
  rw [Eu_eq_injc, Eu_eq_injc, ← Fintype.card_congr e.toEquiv, injc_iso]

namespace Pend

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {c : V → Bool} {a b : ℕ} {P Q : ℕ → V}

/-- The new colouring is proper for the merged tree. -/
lemma mcol_proper (h : Pend G c a b P Q) : Proper (merge G a P Q h.Pa_ne_Q1) (mcol c a b Q) := by
  intro u w huw
  rcases huw with ⟨huw, hex⟩ | hnew
  · by_cases hu : InP b Q u
    · obtain ⟨k, hk1, hk2, rfl⟩ := hu
      rcases (h.Qadj k hk1 hk2 w).1 huw with rfl | ⟨hkb, rfl⟩
      · by_cases hk : k = 1
        · subst hk; exact absurd (Or.inr ⟨rfl, h.PQ0.symm⟩) hex
        · rw [h.mcol_Q hk1 hk2, h.mcol_Q (by omega) (by omega)]
          have : ((a + k) % 2 = 0) ↔ ¬ ((a + (k - 1)) % 2 = 0) := by omega
          by_cases h1 : (a + k) % 2 = 0 <;> simp_all
      · rw [h.mcol_Q hk1 hk2, h.mcol_Q (by omega) (by omega)]
        have : ((a + k) % 2 = 0) ↔ ¬ ((a + (k + 1)) % 2 = 0) := by omega
        by_cases h1 : (a + k) % 2 = 0 <;> simp_all
    · by_cases hw : InP b Q w
      · obtain ⟨k, hk1, hk2, rfl⟩ := hw
        rcases (h.Qadj k hk1 hk2 u).1 huw.symm with rfl | ⟨hkb, rfl⟩
        · by_cases hk : k = 1
          · subst hk; exact absurd (Or.inl ⟨h.PQ0.symm, rfl⟩) hex
          · exact absurd ⟨k - 1, by omega, by omega, rfl⟩ hu
        · exact absurd ⟨k + 1, by omega, by omega, rfl⟩ hu
      · rw [mcol_R hu, mcol_R hw]; exact h.proper u w huw
  · rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h.mcol_P h.ha le_rfl, h.colP a le_rfl, h.mcol_Q le_rfl h.hb]
      have : (a % 2 = 0) ↔ ¬ ((a + 1) % 2 = 0) := by omega
      by_cases h1 : a % 2 = 0 <;> simp_all
    · rw [h.mcol_P h.ha le_rfl, h.colP a le_rfl, h.mcol_Q le_rfl h.hb]
      have : (a % 2 = 0) ↔ ¬ ((a + 1) % 2 = 0) := by omega
      by_cases h1 : a % 2 = 0 <;> simp_all

end Pend
end TreeEuler
end EU9

section EU10
open Finset

namespace TreeEuler
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A geodesic sequence `A 0 = s, …, A d`. -/
structure Geo (G : SimpleGraph V) (s : V) (d : ℕ) (A : ℕ → V) : Prop where
  A0 : A 0 = s
  adj : ∀ k < d, G.Adj (A k) (A (k + 1))
  ds : ∀ k ≤ d, G.dist s (A k) = k
  de : ∀ k ≤ d, G.dist (A k) (A d) = d - k

lemma geo_of_walk {G : SimpleGraph V} (hG : G.Connected) {s t : V} (w : G.Walk s t)
    (hw : w.length = G.dist s t) : Geo G s w.length w.getVert := by
  have h1 : ∀ k ≤ w.length, G.dist s (w.getVert k) ≤ k := fun k hk => by
    have := SimpleGraph.dist_le (w.take k); rw [SimpleGraph.Walk.take_length] at this; omega
  have h2 : ∀ k ≤ w.length, G.dist (w.getVert k) t ≤ w.length - k := fun k hk => by
    have := SimpleGraph.dist_le (w.drop k); rw [SimpleGraph.Walk.drop_length] at this; omega
  have h3 : ∀ k, G.dist s t ≤ G.dist s (w.getVert k) + G.dist (w.getVert k) t :=
    fun k => hG.dist_triangle
  refine ⟨w.getVert_zero, fun k hk => w.adj_getVert_succ hk, fun k hk => ?_, fun k hk => ?_⟩
  · have := h1 k hk; have := h2 k hk; have := h3 k; omega
  · rw [w.getVert_length]; have := h1 k hk; have := h2 k hk; have := h3 k; omega

lemma Geo.inj {G : SimpleGraph V} {s : V} {d : ℕ} {A : ℕ → V} (h : Geo G s d A) {i j : ℕ}
    (hi : i ≤ d) (hj : j ≤ d) (he : A i = A j) : i = j := by
  have := h.ds i hi; rw [he, h.ds j hj] at this; omega

/-- Two geodesics from `s` that agree at `i` keep agreeing, if the first one has no
other way forward. -/
lemma follow {G : SimpleGraph V} {s : V} {A B : ℕ → V} {la lb i : ℕ}
    (dA : ∀ k ≤ la, G.dist s (A k) = k) (dB : ∀ k ≤ lb, G.dist s (B k) = k)
    (adjB : ∀ k < lb, G.Adj (B k) (B (k + 1)))
    (nbA : ∀ k, i ≤ k → k < la → ∀ x, G.Adj (A k) x → G.dist s x = k + 1 → x = A (k + 1))
    (hi : A i = B i) : ∀ k, i ≤ k → k ≤ la → k ≤ lb → A k = B k := by
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base => intro _ _; exact hi
  | succ k hk ih =>
    intro h1 h2
    have e := ih (by omega) (by omega)
    have := nbA k hk (by omega) (B (k + 1)) (e ▸ adjB k (by omega)) (dB _ h2)
    exact this.symm

/-- Degree-sum count: a tree on at least two vertices has at least two more leaves than
vertices of degree at least three. -/
lemma leaf_count (T : SimpleGraph V) (hT : T.IsTree) (h2 : 2 ≤ Fintype.card V) :
    (univ.filter fun v => T.degree v ≥ 3).card + 2 ≤ (univ.filter fun v => T.degree v = 1).card := by
  have hpos : ∀ v, 1 ≤ T.degree v := by
    intro v
    obtain ⟨u, hu⟩ : ∃ u, u ≠ v := by
      by_contra hc; push_neg at hc
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.2 fun a b => (hc a).trans (hc b).symm
      omega
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist v u
    have : 0 < p.length := by
      rw [hp]; exact hT.connected.pos_dist_of_ne hu.symm
    have := p.adj_getVert_succ this
    rw [p.getVert_zero] at this
    exact Nat.one_le_iff_ne_zero.2 (fun h0 => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero] at h0
      have : p.getVert (0 + 1) ∈ T.neighborFinset v := by simpa using this
      simp [h0] at this)
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hE := hT.card_edgeFinset
  have hpt : ∀ v, 2 + (if T.degree v ≥ 3 then 1 else 0) ≤ T.degree v + (if T.degree v = 1 then 1 else 0) := by
    intro v; have := hpos v; split_ifs <;> omega
  have := Finset.sum_le_sum (s := univ) fun v _ => hpt v
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, ← sum_filter, ← sum_filter,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at this
  omega

end TreeEuler
end EU10

section EU11
open Finset

namespace TreeEuler
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma nb_two {G : SimpleGraph V} {v x y z : V} (hd : G.degree v ≤ 2) (hy : G.Adj v y)
    (hz : G.Adj v z) (hyz : y ≠ z) (hx : G.Adj v x) : x = y ∨ x = z := by
  by_contra hc; push_neg at hc
  have hsub : ({x, y, z} : Finset V) ⊆ G.neighborFinset v := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simpa
  have := card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, card_insert_of_notMem (by simp [hc.1, hc.2]),
    card_pair hyz] at this
  omega

lemma nb_one {G : SimpleGraph V} {v x y : V} (hd : G.degree v = 1) (hy : G.Adj v y)
    (hx : G.Adj v x) : x = y := by
  by_contra hc
  have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset v := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl <;> simpa
  have := card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, card_pair hc] at this
  omega

/-- Pendant path hanging from `s`, of length `a`. -/
structure PPath (G : SimpleGraph V) (s : V) (a : ℕ) (P : ℕ → V) : Prop where
  ha : 1 ≤ a
  P0 : P 0 = s
  ds : ∀ k ≤ a, G.dist s (P k) = k
  Padj : ∀ k, 1 ≤ k → k ≤ a → ∀ x, G.Adj (P k) x ↔ (x = P (k - 1) ∨ (k < a ∧ x = P (k + 1)))

/-- From a leaf, the shortest path to the nearest vertex of degree at least three is
a pendant path. -/
lemma pend_of_leaf {G : SimpleGraph V} (hG : G.Connected) {l s : V} (hl : G.degree l = 1)
    (hs : G.degree s ≥ 3) (hmin : ∀ s', G.degree s' ≥ 3 → G.dist l s ≤ G.dist l s') :
    ∃ a P, PPath G s a P ∧ P a = l := by
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist s l
  have g := geo_of_walk hG w hw
  set d := w.length
  have hsl : s ≠ l := by rintro rfl; omega
  have hd : 1 ≤ d := by rw [hw]; exact hG.pos_dist_of_ne hsl
  have hend : w.getVert d = l := w.getVert_length
  refine ⟨d, w.getVert, ⟨hd, g.A0, g.ds, ?_⟩, hend⟩
  intro k hk1 hk2 x
  have adjL : G.Adj (w.getVert k) (w.getVert (k - 1)) := by
    have := g.adj (k - 1) (by omega); rw [show k - 1 + 1 = k by omega] at this; exact this.symm
  constructor
  · intro hx
    by_cases hkd : k = d
    · subst hkd; left; rw [hend] at hx adjL; exact nb_one hl adjL hx
    · have hdeg : G.degree (w.getVert k) ≤ 2 := by
        by_contra hc; push_neg at hc
        have h1 := hmin _ hc
        have h2 := g.de k hk2
        rw [hend, SimpleGraph.dist_comm] at h2
        rw [SimpleGraph.dist_comm, ← hw] at h1
        omega
      have adjR := g.adj k (by omega)
      have hne : w.getVert (k - 1) ≠ w.getVert (k + 1) := fun he => by
        have := g.inj (by omega) (by omega) he; omega
      rcases nb_two hdeg adjL adjR hne hx with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by omega, h⟩
  · rintro (rfl | ⟨hk, rfl⟩)
    · exact adjL
    · exact g.adj k hk

/-- Two pendant paths from `s` with different ends meet only at `s`. -/
lemma PPath.disj {G : SimpleGraph V} {s : V} {a b : ℕ} {P Q : ℕ → V} (hP : PPath G s a P)
    (hQ : PPath G s b Q) (hne : P a ≠ Q b) :
    ∀ i j, 1 ≤ i → i ≤ a → 1 ≤ j → j ≤ b → P i ≠ Q j := by
  intro i j hi1 hi2 hj1 hj2 he
  have hij : i = j := by have := hP.ds i hi2; rw [he, hQ.ds j hj2] at this; omega
  subst hij
  have nb : ∀ {a : ℕ} {P : ℕ → V}, PPath G s a P → ∀ k, i ≤ k → k < a → ∀ x, G.Adj (P k) x →
      G.dist s x = k + 1 → x = P (k + 1) := by
    intro a P hP k hk1 hk2 x hx hdx
    rcases (hP.Padj k (by omega) (by omega) x).1 hx with h | ⟨_, h⟩
    · rw [h, hP.ds _ (by omega)] at hdx; omega
    · exact h
  have adjQ : ∀ {b : ℕ} {Q : ℕ → V}, PPath G s b Q → ∀ k < b, G.Adj (Q k) (Q (k + 1)) := by
    intro b Q hQ k hk
    by_cases hk0 : k = 0
    · subst hk0; exact ((hQ.Padj 1 le_rfl (by omega) (Q 0)).2 (Or.inl rfl)).symm
    · exact (hQ.Padj k (by omega) (by omega) _).2 (Or.inr ⟨hk, rfl⟩)
  have F := follow hP.ds hQ.ds (adjQ hQ) (nb hP) he
  have F' := follow hQ.ds hP.ds (adjQ hP) (nb hQ) he.symm
  rcases lt_trichotomy a b with hab | rfl | hab
  · have e := F a hi2 le_rfl hab.le
    have := (hP.Padj a (by omega) le_rfl (Q (a + 1))).1 (e ▸ adjQ hQ a hab)
    rcases this with h | ⟨h, _⟩
    · have h1 := hQ.ds (a + 1) hab; rw [h, hP.ds _ (by omega)] at h1; omega
    · omega
  · exact hne (F a hi2 le_rfl le_rfl)
  · have e := F' b hj2 le_rfl hab.le
    have := (hQ.Padj b (by omega) le_rfl (P (b + 1))).1 (e ▸ adjQ hP b hab)
    rcases this with h | ⟨h, _⟩
    · have h1 := hP.ds (b + 1) hab; rw [h, hQ.ds _ (by omega)] at h1; omega
    · omega

end TreeEuler
end EU11

section EU12
open Finset

namespace TreeEuler
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A tree with a vertex of degree at least three has a vertex `s` of degree at least three
with two pendant paths that meet only at `s`. -/
lemma exists_two_pend (T : SimpleGraph V) (hT : T.IsTree) {v0 : V} (hv0 : T.degree v0 ≥ 3) :
    ∃ s a b P Q, PPath T s a P ∧ PPath T s b Q ∧
      (∀ i j, 1 ≤ i → i ≤ a → 1 ≤ j → j ≤ b → P i ≠ Q j) ∧ T.degree s ≥ 3 := by
  have hcard : 2 ≤ Fintype.card V := by
    have := card_le_univ (T.neighborFinset v0)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this; omega
  set S := univ.filter fun v => T.degree v ≥ 3
  set L := univ.filter fun v => T.degree v = 1
  have hSne : S.Nonempty := ⟨v0, by simp [S, hv0]⟩
  have hlt : S.card < L.card := by have := leaf_count T hT hcard; simp only [S, L]; omega
  let f : V → V := fun l => Classical.choose (S.exists_min_image (fun s => T.dist l s) hSne)
  have hf : ∀ l, f l ∈ S ∧ ∀ s' ∈ S, T.dist l (f l) ≤ T.dist l s' := fun l =>
    Classical.choose_spec (S.exists_min_image (fun s => T.dist l s) hSne)
  obtain ⟨l1, hl1, l2, hl2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (f := f) (fun l _ => (hf l).1)
  simp only [L, mem_filter, mem_univ, true_and] at hl1 hl2
  have hs1 := (hf l1).1; simp only [S, mem_filter, mem_univ, true_and] at hs1
  obtain ⟨a, P, hP, hPa⟩ := pend_of_leaf hT.connected hl1 hs1
    (fun s' hs' => (hf l1).2 s' (by simp [S, hs']))
  have hs2 : T.degree (f l2) ≥ 3 := by rw [← heq]; exact hs1
  obtain ⟨b, Q, hQ, hQb⟩ := pend_of_leaf hT.connected hl2 hs2
    (fun s' hs' => (hf l2).2 s' (by simp [S, hs']))
  rw [← heq] at hQ
  exact ⟨f l1, a, b, P, Q, hP, hQ, hP.disj hQ (by rw [hPa, hQb]; exact hne), hs1⟩

lemma pend_of {G : SimpleGraph V} {s : V} {a b : ℕ} {P Q : ℕ → V} (hP : PPath G s a P)
    (hQ : PPath G s b Q) (hd : ∀ i j, 1 ≤ i → i ≤ a → 1 ≤ j → j ≤ b → P i ≠ Q j)
    (hs : G.degree s ≥ 3) (c : V → Bool) (hc : Proper G c) (hcs : c s = true) :
    Pend G c a b P Q := by
  have inj : ∀ {a : ℕ} {P : ℕ → V}, PPath G s a P → ∀ i j, i ≤ a → j ≤ a → P i = P j → i = j := by
    intro a P hP i j hi hj he
    have := hP.ds i hi; rw [he, hP.ds j hj] at this; omega
  refine ⟨hP.ha, hQ.ha, hP.P0.trans hQ.P0.symm, inj hP, inj hQ, hd, hP.Padj, hQ.Padj,
    hP.P0 ▸ hcs, hc, ?_⟩
  by_contra hcon
  push_neg at hcon
  have hsub : G.neighborFinset s ⊆ {P 1, Q 1} := by
    intro r hr
    rw [SimpleGraph.mem_neighborFinset] at hr
    have hr1 : G.dist s r = 1 := (SimpleGraph.dist_eq_one_iff_adj).2 hr
    rw [hP.P0] at hcon
    by_cases h1 : ∀ i, 1 ≤ i → i ≤ a → r ≠ P i
    · obtain ⟨j, hj1, hj2, hj⟩ := hcon r hr h1
      have := hQ.ds j hj2; rw [← hj, hr1] at this; subst this; simp [hj]
    · push_neg at h1
      obtain ⟨i, hi1, hi2, hi⟩ := h1
      have := hP.ds i hi2; rw [← hi, hr1] at this; subst this; simp [hi]
  have := card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at this
  have := card_le_two (a := P 1) (b := Q 1)
  omega

end TreeEuler
end EU12

section EU13
open Finset

namespace TreeEuler
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Pend
variable {G : SimpleGraph V} {c : V → Bool} {a b : ℕ} {P Q : ℕ → V}

lemma Q1_ne_P0 (h : Pend G c a b P Q) : Q 1 ≠ P 0 := by
  rw [h.PQ0]; intro he; have := h.Qinj 1 0 h.hb (by omega) he; omega

lemma not_adj_Pa_Q1 (h : Pend G c a b P Q) : ¬ G.Adj (P a) (Q 1) := by
  intro hadj
  rcases (h.Padj a h.ha le_rfl (Q 1)).1 hadj with he | ⟨hh, _⟩
  · by_cases ha1 : a = 1
    · subst ha1; exact h.Q1_ne_P0 he
    · exact h.PQ (a - 1) 1 (by have := h.ha; omega) (by omega) le_rfl h.hb he.symm
  · omega

lemma adj_P0_Q1 (h : Pend G c a b P Q) : G.Adj (P 0) (Q 1) := by
  have := (h.Qadj 1 le_rfl h.hb (Q 0)).2 (Or.inl rfl)
  rw [← h.PQ0] at this; exact this.symm

lemma merge_conn (h : Pend G c a b P Q) (hG : G.Connected) :
    (merge G a P Q h.Pa_ne_Q1).Connected := by
  set M := merge G a P Q h.Pa_ne_Q1
  have hPk : ∀ k, k ≤ a → M.Reachable (P 0) (P k) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      have hadj : G.Adj (P k) (P (k + 1)) := by
        have := (h.Padj (k + 1) (by omega) hk (P k)).2 (Or.inl rfl); exact this.symm
      refine Or.inl ⟨hadj, ?_⟩
      rintro (⟨_, h2⟩ | ⟨_, h2⟩)
      · exact h.PQ (k + 1) 1 (by omega) hk le_rfl h.hb h2
      · have := h.Pinj (k + 1) 0 hk (by omega) h2; omega
  have hPQ : M.Reachable (P 0) (Q 1) :=
    (hPk a le_rfl).trans (SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hedge : ∀ x y, G.Adj x y → M.Reachable x y := by
    intro x y hxy
    by_cases hb : (x = P 0 ∧ y = Q 1) ∨ (x = Q 1 ∧ y = P 0)
    · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hPQ
      · exact hPQ.symm
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨hxy, hb⟩)
  have hwalk : ∀ x y (p : G.Walk x y), M.Reachable x y := by
    intro x y p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hedge _ _ hadj).trans ih
  haveI := hG.nonempty
  exact ⟨fun x y => hwalk x y (hG.preconnected x y).some⟩

lemma merge_edges (h : Pend G c a b P Q) :
    (merge G a P Q h.Pa_ne_Q1).edgeFinset =
      insert s(P a, Q 1) (G.edgeFinset.erase s(P 0, Q 1)) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_insert, mem_erase,
      ne_eq, Sym2.eq_iff]
    show ((G.Adj x y ∧ ¬ ((x = P 0 ∧ y = Q 1) ∨ (x = Q 1 ∧ y = P 0))) ∨
      ((x = P a ∧ y = Q 1) ∨ (x = Q 1 ∧ y = P a))) ↔ _
    tauto

lemma merge_tree (h : Pend G c a b P Q) (hT : G.IsTree) :
    (merge G a P Q h.Pa_ne_Q1).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨h.merge_conn hT.connected, ?_⟩
  have h1 := hT.card_edgeFinset
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
    h.merge_edges, card_insert_of_notMem, card_erase_of_mem]
  · have : 0 < G.edgeFinset.card := card_pos.2 ⟨s(P 0, Q 1), (SimpleGraph.mem_edgeFinset).2 ((SimpleGraph.mem_edgeSet G).2 h.adj_P0_Q1)⟩
    convert h1 using 2
    omega
  · exact (SimpleGraph.mem_edgeFinset).2 ((SimpleGraph.mem_edgeSet G).2 h.adj_P0_Q1)
  · intro hm
    have := (mem_erase.1 hm).2
    exact h.not_adj_Pa_Q1 ((SimpleGraph.mem_edgeSet G).1 ((SimpleGraph.mem_edgeFinset).1 this))

end Pend
end TreeEuler
end EU13

section EU14
open Finset

namespace TreeEuler
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A tree whose vertices all have degree at most two is a path. -/
lemma iso_path (T : SimpleGraph V) (hT : T.IsTree) (hd : ∀ v, T.degree v ≤ 2) :
    Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
  have hne := hT.connected.nonempty
  by_cases h1 : Fintype.card V ≤ 1
  · have hc : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    let e := Fintype.equivFin V
    refine ⟨⟨e, fun {x y} => ?_⟩⟩
    have hxy : x = y := Fintype.card_le_one_iff.1 h1 x y
    subst hxy
    simp only [SimpleGraph.pathGraph_adj, T.irrefl, iff_false]
    omega
  push_neg at h1
  have hL := leaf_count T hT h1
  obtain ⟨l, hl⟩ : (univ.filter fun v => T.degree v = 1).Nonempty := card_pos.1 (by omega)
  simp only [mem_filter, mem_univ, true_and] at hl
  obtain ⟨u, -, hu⟩ := univ.exists_max_image (fun x => T.dist l x) univ_nonempty
  obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist l u
  have g := geo_of_walk hT.connected w hw
  set d := w.length
  have nbA : ∀ k, 0 ≤ k → k < d → ∀ x, T.Adj (w.getVert k) x → T.dist l x = k + 1 →
      x = w.getVert (k + 1) := by
    intro k _ hk x hx hdx
    by_cases hk0 : k = 0
    · subst hk0; rw [w.getVert_zero] at hx
      have := g.adj 0 hk; rw [w.getVert_zero] at this; exact nb_one hl this hx
    · have adjL : T.Adj (w.getVert k) (w.getVert (k - 1)) := by
        have := g.adj (k - 1) (by omega); rw [show k - 1 + 1 = k by omega] at this; exact this.symm
      have hne : w.getVert (k - 1) ≠ w.getVert (k + 1) := fun he => by
        have := g.inj (by omega) (by omega) he; omega
      rcases nb_two (hd _) adjL (g.adj k hk) hne hx with h | h
      · rw [h, g.ds _ (by omega)] at hdx; omega
      · exact h
  have cover : ∀ x, ∃ k ≤ d, w.getVert k = x := by
    intro x
    obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist l x
    have gq := geo_of_walk hT.connected q hq
    have he : q.length ≤ d := by rw [hq, hw]; exact hu x (mem_univ _)
    have := follow g.ds gq.ds gq.adj nbA (by rw [g.A0, gq.A0]) q.length (Nat.zero_le _) he le_rfl
    exact ⟨q.length, he, this.trans q.getVert_length⟩
  let φ : Fin (d + 1) → V := fun k => w.getVert k
  have hφ : Function.Bijective φ := by
    refine ⟨fun i j hij => Fin.ext (g.inj (by omega) (by omega) hij), fun x => ?_⟩
    obtain ⟨k, hk, rfl⟩ := cover x
    exact ⟨⟨k, by omega⟩, rfl⟩
  have hcard : Fintype.card V = d + 1 := by
    rw [← Fintype.card_fin (d + 1)]; exact (Fintype.card_of_bijective hφ).symm
  rw [hcard]
  let ψ := Equiv.ofBijective φ hφ
  refine ⟨(⟨ψ, fun {i j} => ?_⟩ : SimpleGraph.pathGraph (d + 1) ≃g T).symm⟩
  simp only [ψ, φ, Equiv.ofBijective_apply, SimpleGraph.pathGraph_adj]
  constructor
  · intro hadj
    have hij : (i : ℕ) ≠ j := fun he => T.loopless.irrefl _ (by rw [he] at hadj; exact hadj)
    have h1 : T.dist l (w.getVert j) ≤ T.dist l (w.getVert i) + T.dist (w.getVert i) (w.getVert j) :=
      hT.connected.dist_triangle
    have h2 : T.dist l (w.getVert i) ≤ T.dist l (w.getVert j) + T.dist (w.getVert j) (w.getVert i) :=
      hT.connected.dist_triangle
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj] at h1
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj.symm] at h2
    rw [g.ds _ (by omega), g.ds _ (by omega)] at h1 h2
    omega
  · rintro (h | h)
    · rw [← h]; exact g.adj i (by omega)
    · rw [← h]; exact (g.adj j (by omega)).symm

/-- The parity colouring of the path. -/
def pcol (n : ℕ) : Fin n → Bool := fun i => decide ((i : ℕ) % 2 = 1)

lemma pcol_proper (n : ℕ) : Proper (SimpleGraph.pathGraph n) (pcol n) := by
  intro u w h
  rw [SimpleGraph.pathGraph_adj] at h
  simp only [pcol, ne_eq, decide_eq_decide]
  omega

lemma Eu_path_col (n : ℕ) (c : Fin n → Bool) (hc : Proper (SimpleGraph.pathGraph n) c) :
    Eu (SimpleGraph.pathGraph n) c = Eu (SimpleGraph.pathGraph n) (pcol n) := by
  cases n with
  | zero => congr 1; funext i; exact i.elim0
  | succ n =>
    rcases proper_unique _ (SimpleGraph.connected_pathGraph_add_one n) (pcol _) c
      (pcol_proper _) hc with h | h
    · rw [h]
    · rw [h, Eu_not _ _ (pcol_proper _)]

lemma Eu_of_iso {T : SimpleGraph V} {c : V → Bool} (hc : Proper T c)
    (e : T ≃g SimpleGraph.pathGraph (Fintype.card V)) :
    Eu T c = Eu (SimpleGraph.pathGraph (Fintype.card V)) (pcol _) := by
  rw [← Eu_iso e c, Eu_path_col]
  intro x y hxy
  exact hc _ _ (e.symm.map_adj_iff.2 hxy)

end TreeEuler
end EU14

section EU15
open Finset

namespace TreeEuler
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every tree has a proper 2-colouring (its bipartition). -/
lemma exists_proper (T : SimpleGraph V) (hT : T.IsTree) : ∃ c : V → Bool, Proper T c := by
  obtain ⟨C⟩ := hT.colorable_two
  refine ⟨fun x => decide (C x = 0), fun u w h => ?_⟩
  have := C.valid h
  intro he
  simp only [decide_eq_decide] at he
  apply this
  have hu := (C u).isLt; have hw := (C w).isLt
  apply Fin.ext
  by_cases h0 : C u = 0
  · rw [h0, he.1 h0]
  · have h0' : C w ≠ 0 := fun h' => h0 (he.2 h')
    have a1 : (C u : ℕ) ≠ 0 := fun h' => h0 (Fin.ext h')
    have a2 : (C w : ℕ) ≠ 0 := fun h' => h0' (Fin.ext h')
    omega

lemma main_aux : ∀ (m : ℕ) (T : SimpleGraph V) (c : V → Bool), T.IsTree → Proper T c →
    Eu T c = m →
    Eu (SimpleGraph.pathGraph (Fintype.card V)) (pcol _) ≤ Eu T c ∧
      ((∃ v, T.degree v ≥ 3) → Eu (SimpleGraph.pathGraph (Fintype.card V)) (pcol _) < Eu T c) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro T c hT hc hm
  by_cases h3 : ∃ v, T.degree v ≥ 3
  · obtain ⟨v0, hv0⟩ := h3
    obtain ⟨s, a, b, P, Q, hP, hQ, hd, hs⟩ := exists_two_pend T hT hv0
    -- choose the colouring in which `s` is a maximum
    obtain ⟨c', hc', hcs, hEu⟩ : ∃ c' : V → Bool, Proper T c' ∧ c' s = true ∧ Eu T c' = Eu T c := by
      by_cases hcs : c s = true
      · exact ⟨c, hc, hcs, rfl⟩
      · refine ⟨fun x => !c x, fun u w h => ?_, by simpa using hcs, Eu_not T c hc⟩
        have := hc u w h; cases h1 : c u <;> cases h2 : c w <;> simp_all
    have hpend := pend_of hP hQ hd hs c' hc' hcs
    have hlt := hpend.merge_lt
    have hT' := hpend.merge_tree hT
    have hc'' := hpend.mcol_proper
    have := (ih _ (by rw [← hm, ← hEu]; exact hlt) _ _ hT' hc'' rfl).1
    have hlt' : Eu (SimpleGraph.pathGraph (Fintype.card V)) (pcol _) < Eu T c := by
      rw [← hEu]; exact lt_of_le_of_lt this hlt
    exact ⟨hlt'.le, fun _ => hlt'⟩
  · push_neg at h3
    obtain ⟨e⟩ := iso_path T hT (fun v => by have := h3 v; omega)
    refine ⟨(Eu_of_iso hc e).ge, fun ⟨v, hv⟩ => absurd (h3 v) (by omega)⟩

/-- **Ehrenborg–Farjoun, Conjecture 5.1.** Let `T` be a tree on the finite vertex set `V`
(`n = |V|` vertices) and `c` a proper 2-colouring of it (every tree has one, `exists_proper`,
and the count does not depend on which one: `Eu_not`, `proper_unique`). `Eu T c` is the number
of bijections `V → {0, …, n-1}` in which every vertex with `c = false` gets a smaller label than
all its neighbours. Then `Eu T c` is at least the corresponding number for the path on `n`
vertices, with equality exactly when `T` is isomorphic to the path. -/
theorem tree_euler_ge_path (T : SimpleGraph V) (hT : T.IsTree) (c : V → Bool) (hc : Proper T c) :
    Eu (SimpleGraph.pathGraph (Fintype.card V)) (pcol _) ≤ Eu T c ∧
      (Eu T c = Eu (SimpleGraph.pathGraph (Fintype.card V)) (pcol _) ↔
        Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V))) := by
  have H := main_aux _ T c hT hc rfl
  refine ⟨H.1, fun he => ?_, fun ⟨e⟩ => Eu_of_iso hc e⟩
  apply iso_path T hT
  intro v
  by_contra hv
  push_neg at hv
  have := H.2 ⟨v, hv⟩
  omega

end TreeEuler
end EU15

#print axioms TreeEuler.tree_euler_ge_path
#print axioms TreeEuler.Eu_not
#print axioms TreeEuler.exists_proper
