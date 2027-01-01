import Mathlib

/-!
# Zara's ℓ1-segment observation

`cnt lo hi` counts the permutations `v` of `Fin n` with `lo i ≤ v i ≤ hi i` for every `i`.
-/

namespace Zara

open Finset

variable {n : ℕ}

/-- Number of permutations `v` with `lo i ≤ v i ≤ hi i` for all rows `i`. -/
def cnt (lo hi : Fin n → ℕ) : ℕ :=
  (univ.filter fun v : Equiv.Perm (Fin n) => ∀ i, lo i ≤ (v i).val ∧ (v i).val ≤ hi i).card

/-- (a) Rows may be permuted. -/
theorem cnt_reindex (σ : Equiv.Perm (Fin n)) (lo hi : Fin n → ℕ) :
    cnt (lo ∘ σ) (hi ∘ σ) = cnt lo hi := by
  unfold cnt
  apply Finset.card_bij (fun v _ => σ.symm.trans v)
  · intro v hv
    simp only [mem_filter, mem_univ, true_and, Function.comp] at hv ⊢
    intro i
    have := hv (σ.symm i)
    simpa using this
  · intro a _ b _ h
    ext x
    have := congrArg (fun e : Equiv.Perm (Fin n) => e (σ x)) h
    simp at this; rw [this]
  · intro v hv
    refine ⟨σ.trans v, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, Function.comp] at hv ⊢
      intro i
      simpa using hv (σ i)
    · ext x; simp

/-- (b) Enlarging intervals. -/
theorem cnt_mono {lo hi lo' hi' : Fin n → ℕ} (h1 : ∀ i, lo' i ≤ lo i) (h2 : ∀ i, hi i ≤ hi' i) :
    cnt lo hi ≤ cnt lo' hi' := by
  unfold cnt
  apply Finset.card_le_card
  intro v hv
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  intro i
  exact ⟨le_trans (h1 i) (hv i).1, le_trans (hv i).2 (h2 i)⟩

/-- (c) Uncrossing: rows `i ≠ j` with `lo i ≤ lo j` and `hi j ≤ hi i`; exchanging the upper
ends does not decrease the count. -/
theorem cnt_uncross (lo hi : Fin n → ℕ) {i j : Fin n} (hij : i ≠ j) (hlo : lo i ≤ lo j)
    (hhi : hi j ≤ hi i) : cnt lo hi ≤ cnt lo (hi ∘ Equiv.swap i j) := by
  unfold cnt
  classical
  let f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun v =>
    if (v i).val ≤ hi j then v else v * Equiv.swap i j
  apply Finset.card_le_card_of_injOn f
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    intro x
    by_cases hc : (v i).val ≤ hi j
    · simp only [f, hc, ite_true, Function.comp]
      by_cases hxi : x = i
      · rw [hxi]; simp [Equiv.swap_apply_left]; exact ⟨(hv i).1, hc⟩
      by_cases hxj : x = j
      · rw [hxj]; simp [Equiv.swap_apply_right]; exact ⟨(hv j).1, le_trans (hv j).2 hhi⟩
      rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]; exact hv x
    · simp only [f, hc, ite_false, Function.comp, Equiv.Perm.mul_apply]
      by_cases hxi : x = i
      · rw [hxi]
        simp [Equiv.swap_apply_left]
        exact ⟨le_trans hlo (hv j).1, (hv j).2⟩
      by_cases hxj : x = j
      · rw [hxj]
        simp [Equiv.swap_apply_right]
        exact ⟨le_trans (le_trans (hv j).1 (hv j).2) (by omega), (hv i).2⟩
      rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]; exact hv x
  · intro a ha b hb hab
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    have key : ∀ v : Equiv.Perm (Fin n), (∀ x, lo x ≤ (v x).val ∧ (v x).val ≤ hi x) →
        (((f v) j).val ≤ hi j ↔ (v i).val ≤ hi j) := by
      intro v hv
      by_cases hc : (v i).val ≤ hi j
      · simp only [f, hc, ite_true]; simp [(hv j).2]
      · simp only [f, hc, ite_false, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    have ka := key a ha
    have kb := key b hb
    by_cases hca : (a i).val ≤ hi j <;> by_cases hcb : (b i).val ≤ hi j
    · simpa [f, hca, hcb] using hab
    · exfalso; rw [hab] at ka; exact hcb (kb.1 (ka.2 hca))
    · exfalso; rw [hab] at ka; exact hca (ka.1 (kb.2 hcb))
    · simp only [f, hca, hcb, ite_false] at hab
      exact mul_right_cancel hab

/-! ## Boards of permutations -/

def blo (u : Equiv.Perm (Fin n)) (i : Fin n) : ℕ := min i.val (u i).val
def bhi (u : Equiv.Perm (Fin n)) (i : Fin n) : ℕ := max i.val (u i).val

/-- `seg u` is the size of the ℓ1-segment `[id, u]`. -/
def seg (u : Equiv.Perm (Fin n)) : ℕ := cnt (blo u) (bhi u)

theorem sum_swap (F : Fin n → ℕ → ℕ) (u : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    (∑ x, F x ((u * Equiv.swap i j) x).val) + F i (u i).val + F j (u j).val
      = (∑ x, F x (u x).val) + F i (u j).val + F j (u i).val := by
  have hj : j ∈ (univ : Finset (Fin n)).erase i := by simp [Ne.symm hij]
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ hj,
    ← Finset.add_sum_erase (univ) (fun x => F x (u x).val) (mem_univ i),
    ← Finset.add_sum_erase _ (fun x => F x (u x).val) hj]
  have hrest : ∑ x ∈ ((univ : Finset (Fin n)).erase i).erase j, F x ((u * Equiv.swap i j) x).val
      = ∑ x ∈ ((univ : Finset (Fin n)).erase i).erase j, F x (u x).val := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [mem_erase] at hx
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.1]
  rw [hrest]
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- ℓ1 distance from the identity. -/
def L1 (u : Equiv.Perm (Fin n)) : ℕ := ∑ x, (max x.val (u x).val - min x.val (u x).val)
/-- Secondary potential. -/
def S (u : Equiv.Perm (Fin n)) : ℕ := ∑ x, x.val * (u x).val

def P (u : Equiv.Perm (Fin n)) : ℕ := L1 u * (n ^ 3 + 1) + S u

theorem S_lt (u : Equiv.Perm (Fin n)) : S u < n ^ 3 + 1 := by
  unfold S
  have : ∑ x : Fin n, x.val * (u x).val ≤ ∑ _x : Fin n, n * n :=
    Finset.sum_le_sum fun x _ => Nat.mul_le_mul x.isLt.le (u x).isLt.le
  simp at this
  have h3 : n * (n * n) = n ^ 3 := by ring
  omega

theorem L1_le (u : Equiv.Perm (Fin n)) : L1 u ≤ n * n := by
  unfold L1
  have : ∑ x : Fin n, (max x.val (u x).val - min x.val (u x).val) ≤ ∑ _x : Fin n, n :=
    Finset.sum_le_sum fun x _ => by have := x.isLt; have := (u x).isLt; omega
  simpa using this

theorem P_le (u : Equiv.Perm (Fin n)) : P u ≤ n * n * (n ^ 3 + 1) + n ^ 3 := by
  unfold P
  have h1 := L1_le u
  have h2 := S_lt u
  have := Nat.mul_le_mul_right (n ^ 3 + 1) h1
  omega

/-- If `L1` goes up, `P` goes up. -/
theorem P_lt_of_L1 {u u' : Equiv.Perm (Fin n)} (h : L1 u < L1 u') : P u < P u' := by
  unfold P
  have h2 := S_lt u
  have : (L1 u + 1) * (n ^ 3 + 1) ≤ L1 u' * (n ^ 3 + 1) := Nat.mul_le_mul_right _ h
  nlinarith

theorem P_lt_of_S {u u' : Equiv.Perm (Fin n)} (h : L1 u = L1 u') (h' : S u < S u') :
    P u < P u' := by
  unfold P; rw [h]; omega

theorem L1_swap (u : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    L1 (u * Equiv.swap i j) + (max i.val (u i).val - min i.val (u i).val)
      + (max j.val (u j).val - min j.val (u j).val)
    = L1 u + (max i.val (u j).val - min i.val (u j).val)
      + (max j.val (u i).val - min j.val (u i).val) :=
  sum_swap (fun x y => max x.val y - min x.val y) u hij

theorem S_swap (u : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    S (u * Equiv.swap i j) + i.val * (u i).val + j.val * (u j).val
    = S u + i.val * (u j).val + j.val * (u i).val :=
  sum_swap (fun x y => x.val * y) u hij

theorem swap_i (u : Equiv.Perm (Fin n)) (i j : Fin n) : (u * Equiv.swap i j) i = u j := by
  simp [Equiv.Perm.mul_apply]
theorem swap_j (u : Equiv.Perm (Fin n)) (i j : Fin n) : (u * Equiv.swap i j) j = u i := by
  simp [Equiv.Perm.mul_apply]
theorem swap_o (u : Equiv.Perm (Fin n)) {i j x : Fin n} (hi : x ≠ i) (hj : x ≠ j) :
    (u * Equiv.swap i j) x = u x := by
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi hj]

/-- One step: a move that does not lower `seg` and raises `P`. -/
theorem move (u : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i < j)
    (h : (i.val < (u i).val ∧ j.val < (u j).val ∧ (u j).val < (u i).val) ∨
         ((u i).val < i.val ∧ (u j).val < j.val ∧ (u j).val < (u i).val) ∨
         (i.val ≤ (u i).val ∧ (u i).val < (u j).val ∧ (u j).val ≤ j.val) ∨
         ((u i).val ≤ i.val ∧ j.val ≤ (u j).val)) :
    seg u ≤ seg (u * Equiv.swap i j) ∧ P u < P (u * Equiv.swap i j) := by
  have hne : i ≠ j := ne_of_lt hij
  have hij' : i.val < j.val := hij
  have hL := L1_swap u hne
  have hS := S_swap u hne
  have e_i := swap_i u i j
  have e_j := swap_j u i j
  have hu : (u i).val ≠ (u j).val := fun h => hne (u.injective (Fin.ext h))
  unfold seg
  rcases h with h | h | h | h
  · -- nested up-rows: swap upper ends
    refine ⟨?_, ?_⟩
    · have hb : blo (u * Equiv.swap i j) = blo u := by
        funext x
        by_cases hxi : x = i
        · subst hxi; simp only [blo, e_i]; omega
        by_cases hxj : x = j
        · subst hxj; simp only [blo, e_j]; omega
        simp only [blo, swap_o u hxi hxj]
      have hh : bhi (u * Equiv.swap i j) = bhi u ∘ Equiv.swap i j := by
        funext x
        by_cases hxi : x = i
        · subst hxi; simp only [bhi, e_i, Function.comp, Equiv.swap_apply_left]; omega
        by_cases hxj : x = j
        · subst hxj; simp only [bhi, e_j, Function.comp, Equiv.swap_apply_right]; omega
        simp only [bhi, swap_o u hxi hxj, Function.comp, Equiv.swap_apply_of_ne_of_ne hxi hxj]
      rw [hb, hh]
      exact cnt_uncross _ _ hne (by simp only [blo]; omega) (by simp only [bhi]; omega)
    · apply P_lt_of_S
      · rw [e_i, e_j] at *; omega
      · rw [e_i, e_j] at *
        have : i.val * (u i).val + j.val * (u j).val < i.val * (u j).val + j.val * (u i).val := by
          nlinarith
        omega
  · -- nested down-rows: swap lower ends
    refine ⟨?_, ?_⟩
    · have hh : bhi (u * Equiv.swap i j) = bhi u := by
        funext x
        by_cases hxi : x = i
        · subst hxi; simp only [bhi, e_i]; omega
        by_cases hxj : x = j
        · subst hxj; simp only [bhi, e_j]; omega
        simp only [bhi, swap_o u hxi hxj]
      have hb : blo (u * Equiv.swap i j) = blo u ∘ Equiv.swap i j := by
        funext x
        by_cases hxi : x = i
        · subst hxi; simp only [blo, e_i, Function.comp, Equiv.swap_apply_left]; omega
        by_cases hxj : x = j
        · subst hxj; simp only [blo, e_j, Function.comp, Equiv.swap_apply_right]; omega
        simp only [blo, swap_o u hxi hxj, Function.comp, Equiv.swap_apply_of_ne_of_ne hxi hxj]
      rw [hb, hh]
      -- reindex: cnt (lo ∘ s) hi = cnt lo (hi ∘ s)
      have hr := cnt_reindex (Equiv.swap i j) (blo u ∘ Equiv.swap i j) (bhi u)
      have hs : (blo u ∘ Equiv.swap i j) ∘ Equiv.swap i j = blo u := by
        funext x; simp
      rw [hs] at hr
      rw [← hr]
      exact cnt_uncross _ _ (Ne.symm hne) (by simp only [blo]; omega) (by simp only [bhi]; omega)
        |>.trans (le_of_eq (by rw [Equiv.swap_comm]))
    · apply P_lt_of_S
      · rw [e_i, e_j] at *; omega
      · rw [e_i, e_j] at *
        have : i.val * (u i).val + j.val * (u j).val < i.val * (u j).val + j.val * (u i).val := by
          nlinarith
        omega
  · -- growing pair, first kind
    refine ⟨?_, ?_⟩
    · apply cnt_mono
      · intro x
        by_cases hxi : x = i
        · subst hxi; simp only [blo, e_i]; omega
        by_cases hxj : x = j
        · subst hxj; simp only [blo, e_j]; omega
        simp only [blo, swap_o u hxi hxj, le_refl]
      · intro x
        by_cases hxi : x = i
        · subst hxi; simp only [bhi, e_i]; omega
        by_cases hxj : x = j
        · subst hxj; simp only [bhi, e_j]; omega
        simp only [bhi, swap_o u hxi hxj, le_refl]
    · apply P_lt_of_L1; rw [e_i, e_j] at *; omega
  · -- growing pair, second kind: compare after exchanging rows
    refine ⟨?_, ?_⟩
    · rw [← cnt_reindex (Equiv.swap i j) (blo u) (bhi u)]
      apply cnt_mono
      · intro x
        by_cases hxi : x = i
        · subst hxi; simp only [blo, e_i, Function.comp, Equiv.swap_apply_left]; omega
        by_cases hxj : x = j
        · subst hxj; simp only [blo, e_j, Function.comp, Equiv.swap_apply_right]; omega
        simp only [blo, swap_o u hxi hxj, Function.comp, Equiv.swap_apply_of_ne_of_ne hxi hxj,
          le_refl]
      · intro x
        by_cases hxi : x = i
        · subst hxi; simp only [bhi, e_i, Function.comp, Equiv.swap_apply_left]; omega
        by_cases hxj : x = j
        · subst hxj; simp only [bhi, e_j, Function.comp, Equiv.swap_apply_right]; omega
        simp only [bhi, swap_o u hxi hxj, Function.comp, Equiv.swap_apply_of_ne_of_ne hxi hxj,
          le_refl]
    · apply P_lt_of_L1; rw [e_i, e_j] at *; omega

/-! ## Permutations with no move left -/

/-- A strictly increasing run grows by at least one per step. -/
theorem mono_gap (g : ℕ → ℕ) (a b : ℕ) (hm : ∀ x y, a ≤ x → x < y → y < b → g x < g y) :
    ∀ d x, a ≤ x → x + d < b → g x + d ≤ g (x + d) := by
  intro d
  induction d with
  | zero => intro x _ _; simp
  | succ d ih =>
    intro x hx hxd
    have h1 := ih x hx (by omega)
    have h2 := hm (x + d) (x + d + 1) (by omega) (by omega) hxd
    have : x + (d + 1) = x + d + 1 := by ring
    rw [this]; omega

def rlo (n k : ℕ) (i : Fin n) : ℕ := if i.val + k < n then i.val else i.val + k - n
def rhi (n k : ℕ) (i : Fin n) : ℕ := if i.val + k < n then i.val + k else i.val
def slo (n m : ℕ) (i : Fin n) : ℕ := if i.val < m then i.val else if i.val = m then m else i.val - m - 1
def shi (n m : ℕ) (i : Fin n) : ℕ := if i.val < m then i.val + m + 1 else if i.val = m then m else i.val

/-- No move applies. -/
def Stuck (u : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → ¬ ((i.val < (u i).val ∧ j.val < (u j).val ∧ (u j).val < (u i).val) ∨
         ((u i).val < i.val ∧ (u j).val < j.val ∧ (u j).val < (u i).val) ∨
         (i.val ≤ (u i).val ∧ (u i).val < (u j).val ∧ (u j).val ≤ j.val) ∨
         ((u i).val ≤ i.val ∧ j.val ≤ (u j).val))

theorem stuck_board (u : Equiv.Perm (Fin n)) (hu : Stuck u) (hn : 1 ≤ n) :
    (∃ k, 1 ≤ k ∧ k ≤ n - 1 ∧ blo u = rlo n k ∧ bhi u = rhi n k) ∨
    (∃ m, n = 2 * m + 1 ∧ blo u = slo n m ∧ bhi u = shi n m) := by
  classical
  let g : ℕ → ℕ := fun x => if h : x < n then (u ⟨x, h⟩).val else 0
  have gdef : ∀ x (h : x < n), g x = (u ⟨x, h⟩).val := fun x h => by simp [g, h]
  have glt : ∀ x, x < n → g x < n := fun x h => by rw [gdef x h]; exact (u _).isLt
  have ginj : ∀ x y, x < n → y < n → x ≠ y → g x ≠ g y := by
    intro x y hx hy hxy he
    rw [gdef x hx, gdef y hy] at he
    exact hxy (congrArg Fin.val (u.injective (Fin.ext he)))
  have T : ∀ x y, x < y → y < n →
      ¬(x < g x ∧ y < g y ∧ g y < g x) ∧ ¬(g x < x ∧ g y < y ∧ g y < g x) ∧
      ¬(x ≤ g x ∧ g x < g y ∧ g y ≤ y) ∧ ¬(g x ≤ x ∧ y ≤ g y) := by
    intro x y hxy hy
    have h := hu ⟨x, by omega⟩ ⟨y, hy⟩ hxy
    rw [gdef x (by omega), gdef y hy]
    refine ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr (Or.inl h')),
      fun h' => h (Or.inr (Or.inr (Or.inl h'))), fun h' => h (Or.inr (Or.inr (Or.inr h')))⟩
  have hblo : ∀ x (h : x < n), blo u ⟨x, h⟩ = min x (g x) := fun x h => by
    simp [blo, gdef x h]
  have hbhi : ∀ x (h : x < n), bhi u ⟨x, h⟩ = max x (g x) := fun x h => by
    simp [bhi, gdef x h]
  by_cases hF : ∃ f, f < n ∧ g f = f
  · obtain ⟨f, hf, hgf⟩ := hF
    have hU : ∀ x, x < f → f < g x := by
      intro x hx
      have t := T x f hx hf
      have hne := ginj x f (by omega) hf (by omega)
      by_cases h1 : g x ≤ x
      · exact absurd ⟨h1, hgf.ge⟩ t.2.2.2
      · by_contra h2; exact t.2.2.1 ⟨by omega, by omega, by omega⟩
    have hD : ∀ y, f < y → y < n → g y < f := by
      intro y hy hyn
      have t := T f y hy hyn
      have hne := ginj y f hyn hf (by omega)
      by_cases h1 : y ≤ g y
      · exact absurd ⟨hgf.le, h1⟩ t.2.2.2
      · by_contra h2; exact t.2.2.1 ⟨by omega, by omega, by omega⟩
    have mU : ∀ x y, 0 ≤ x → x < y → y < f → g x < g y := by
      intro x y _ hxy hyf
      have t := (T x y hxy (by omega)).1
      have h1 := hU x (by omega); have h2 := hU y hyf
      have hne := ginj x y (by omega) (by omega) (by omega)
      by_contra h3; exact t ⟨by omega, by omega, by omega⟩
    have mD : ∀ x y, f + 1 ≤ x → x < y → y < n → g x < g y := by
      intro x y hx hxy hy
      have t := (T x y hxy hy).2.1
      have h1 := hD x (by omega) (by omega); have h2 := hD y (by omega) hy
      have hne := ginj x y (by omega) hy (by omega)
      by_contra h3; exact t ⟨by omega, by omega, by omega⟩
    have gU := mono_gap g 0 f mU
    have gD := mono_gap g (f + 1) n mD
    -- n = 2f+1
    have hn2 : n = 2 * f + 1 := by
      have A : 1 ≤ f → 2 * f + 1 ≤ n := by
        intro h1
        have a1 := gU (f - 1) 0 le_rfl (by omega)
        have a2 := hU 0 (by omega)
        have a3 := glt (f - 1) (by omega)
        simp at a1; omega
      have B : f + 1 ≤ n - 1 → n ≤ 2 * f + 1 := by
        intro h1
        have b1 := gD (n - 1 - (f + 1)) (f + 1) le_rfl (by omega)
        have b2 := hD (n - 1) (by omega) (by omega)
        have : f + 1 + (n - 1 - (f + 1)) = n - 1 := by omega
        rw [this] at b1; omega
      by_cases h1 : 1 ≤ f <;> by_cases h2 : f + 1 ≤ n - 1
      · have := A h1; have := B h2; omega
      · have := A h1; omega
      · have := B h2; omega
      · omega
    have vU : ∀ x, x < f → g x = x + f + 1 := by
      intro x hx
      have a1 := gU x 0 le_rfl (by omega)
      have a2 := hU 0 (by omega)
      have a3 := gU (f - 1 - x) x (by omega) (by omega)
      have a4 := glt (f - 1) (by omega)
      have : x + (f - 1 - x) = f - 1 := by omega
      rw [this] at a3; simp at a1; omega
    have vD : ∀ y, f < y → y < n → g y = y - f - 1 := by
      intro y hy hyn
      have b1 := gD (y - (f + 1)) (f + 1) le_rfl (by omega)
      have b3 := gD (n - 1 - y) y (by omega) (by omega)
      have b4 := hD (n - 1) (by omega) (by omega)
      have : f + 1 + (y - (f + 1)) = y := by omega
      have : y + (n - 1 - y) = n - 1 := by omega
      simp_all; omega
    right
    refine ⟨f, hn2, ?_, ?_⟩
    · funext ⟨x, hx⟩
      rw [hblo x hx]; simp only [slo]
      rcases lt_trichotomy x f with h | h | h
      · rw [vU x h]; simp [h]; omega
      · subst h; simp [hgf]
      · rw [vD x h hx]; simp [show ¬ x < f by omega, show x ≠ f by omega]; omega
    · funext ⟨x, hx⟩
      rw [hbhi x hx]; simp only [shi]
      rcases lt_trichotomy x f with h | h | h
      · rw [vU x h]; simp [h]; omega
      · subst h; simp [hgf]
      · rw [vD x h hx]; simp [show ¬ x < f by omega, show x ≠ f by omega]; try omega
  · push_neg at hF
    have hlast : g (n - 1) < n - 1 := by
      have := glt (n - 1) (by omega); have := hF (n - 1) (by omega); omega
    have hex : ∃ x, x < n ∧ g x < x := ⟨n - 1, by omega, hlast⟩
    let p := Nat.find hex
    have hp : p < n ∧ g p < p := Nat.find_spec hex
    have hU : ∀ x, x < p → x < g x := by
      intro x hx
      have h1 := Nat.find_min hex hx
      have h2 := hF x (by omega)
      push_neg at h1; have := h1 (by omega); omega
    have hD : ∀ y, p ≤ y → y < n → g y < y := by
      intro y hy hyn
      rcases Nat.eq_or_lt_of_le hy with h | h
      · subst h; exact hp.2
      · have t := (T p y h hyn).2.2.2
        have h2 := hF y hyn
        by_contra h3; exact t ⟨hp.2.le, by omega⟩
    have hpos : 1 ≤ p := by
      by_contra h; have : p = 0 := by omega
      have := hp.2; omega
    have cross : ∀ x y, x < p → p ≤ y → y < n → g y < g x := by
      intro x y hx hy hyn
      have t := (T x y (by omega) hyn).2.2.1
      have h1 := hU x hx; have h2 := hD y hy hyn
      have hne := ginj x y (by omega) hyn (by omega)
      by_contra h3; exact t ⟨by omega, by omega, by omega⟩
    have mU : ∀ x y, 0 ≤ x → x < y → y < p → g x < g y := by
      intro x y _ hxy hyp
      have t := (T x y hxy (by omega)).1
      have h1 := hU x (by omega); have h2 := hU y hyp
      have hne := ginj x y (by omega) (by omega) (by omega)
      by_contra h3; exact t ⟨by omega, by omega, by omega⟩
    have mD : ∀ x y, p ≤ x → x < y → y < n → g x < g y := by
      intro x y hx hxy hy
      have t := (T x y hxy hy).2.1
      have h1 := hD x hx (by omega); have h2 := hD y (by omega) hy
      have hne := ginj x y (by omega) hy (by omega)
      by_contra h3; exact t ⟨by omega, by omega, by omega⟩
    have gU := mono_gap g 0 p mU
    have gD := mono_gap g p n mD
    have c0 := cross 0 (n - 1) hpos (by omega) (by omega)
    have d0 := gD (n - 1 - p) p le_rfl (by omega)
    have e0 : p + (n - 1 - p) = n - 1 := by omega
    rw [e0] at d0
    have vU : ∀ x, x < p → g x = x + (n - p) := by
      intro x hx
      have a1 := gU x 0 le_rfl (by omega)
      have a3 := gU (p - 1 - x) x (by omega) (by omega)
      have a4 := glt (p - 1) (by omega)
      have : x + (p - 1 - x) = p - 1 := by omega
      rw [this] at a3; simp at a1; omega
    have vD : ∀ y, p ≤ y → y < n → g y = y - p := by
      intro y hy hyn
      have b1 := gD (y - p) p le_rfl (by omega)
      have b3 := gD (n - 1 - y) y hy (by omega)
      have e1 : p + (y - p) = y := by omega
      have e2 : y + (n - 1 - y) = n - 1 := by omega
      rw [e1] at b1; rw [e2] at b3
      have v0 := vU 0 hpos
      omega
    left
    refine ⟨n - p, by omega, by omega, ?_, ?_⟩
    · funext ⟨x, hx⟩
      rw [hblo x hx]; simp only [rlo]
      by_cases h : x < p
      · rw [vU x h]; simp [show x + (n - p) < n by omega]
      · rw [vD x (by omega) hx]; simp [show ¬ x + (n - p) < n by omega]; omega
    · funext ⟨x, hx⟩
      rw [hbhi x hx]; simp only [rhi]
      by_cases h : x < p
      · rw [vU x h]; simp [show x + (n - p) < n by omega]
      · rw [vD x (by omega) hx]; simp [show ¬ x + (n - p) < n by omega]; try omega

/-! ## The cyclic shifts climb to the middle -/

/-- Upper ends after the first `s` uncrossings of Section 4. -/
def hs (n k s : ℕ) (i : Fin n) : ℕ :=
  if 1 ≤ i.val ∧ i.val ≤ s then i.val - 1 + (n - k)
  else if n - k ≤ i.val ∧ i.val < n - k + s then i.val - (n - k) + k + 1
  else rhi n k i

theorem stage (n k : ℕ) (hk : 1 ≤ k) (hkn : 2 * k + 2 ≤ n) :
    ∀ s, s ≤ k → cnt (rlo n k) (rhi n k) ≤ cnt (rlo n k) (hs n k s) := by
  intro s
  induction s with
  | zero =>
    intro _
    have : hs n k 0 = rhi n k := by
      funext x; simp only [hs]; split_ifs <;> first | rfl | omega
    rw [this]
  | succ s ih =>
    intro hs1
    refine le_trans (ih (by omega)) ?_
    let i : Fin n := ⟨n - k + s, by omega⟩
    let j : Fin n := ⟨s + 1, by omega⟩
    have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this; omega
    have h1 : rlo n k i ≤ rlo n k j := by
      simp only [rlo, i, j]; split_ifs <;> omega
    have h2 : hs n k s j ≤ hs n k s i := by
      simp only [hs, rhi, i, j]; split_ifs <;> omega
    have key := cnt_uncross (rlo n k) (hs n k s) hij h1 h2
    have he : hs n k s ∘ Equiv.swap i j = hs n k (s + 1) := by
      funext x
      simp only [Function.comp]
      by_cases hxi : x = i
      · subst hxi; rw [Equiv.swap_apply_left]; simp only [hs, rhi, i, j]; split_ifs <;> omega
      by_cases hxj : x = j
      · subst hxj; rw [Equiv.swap_apply_right]; simp only [hs, rhi, i, j]; split_ifs <;> omega
      rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
      have hxi' : x.val ≠ n - k + s := fun h => hxi (Fin.ext h)
      have hxj' : x.val ≠ s + 1 := fun h => hxj (Fin.ext h)
      simp only [hs, rhi]; split_ifs <;> omega
    rw [he] at key; exact key

/-- The row permutation of Section 4 (from the uncrossed family to the board of `r_{k+1}`). -/
def rhoF (n k : ℕ) (x : ℕ) : ℕ :=
  if n - k ≤ x then x - (n - k)
  else if 1 ≤ x ∧ x ≤ k then n - k + x - 1
  else if x = 0 then n - k - 1
  else x - 1

def rhoG (n k : ℕ) (y : ℕ) : ℕ :=
  if y < k then n - k + y
  else if y < n - k - 1 then y + 1
  else if y = n - k - 1 then 0
  else y - (n - k) + 1

def rho (n k : ℕ) (hk : 1 ≤ k) (hkn : 2 * k + 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun x := ⟨rhoF n k x.val, by have := x.isLt; unfold rhoF; split_ifs <;> omega⟩
  invFun y := ⟨rhoG n k y.val, by have := y.isLt; unfold rhoG; split_ifs <;> omega⟩
  left_inv x := by
    apply Fin.ext; have := x.isLt; simp only [rhoF, rhoG]; split_ifs <;> omega
  right_inv y := by
    apply Fin.ext; have := y.isLt; simp only
    unfold rhoG
    split_ifs with h1 h2 h3 <;> unfold rhoF <;> split_ifs <;> first | omega | contradiction

theorem chain (n k : ℕ) (hk : 1 ≤ k) (hkn : 2 * k + 2 ≤ n) :
    cnt (rlo n k) (rhi n k) ≤ cnt (rlo n (k + 1)) (rhi n (k + 1)) := by
  refine le_trans (stage n k hk hkn k le_rfl) ?_
  rw [← cnt_reindex (rho n k hk hkn) (rlo n (k + 1)) (rhi n (k + 1))]
  apply cnt_mono
  · intro x
    have := x.isLt
    simp only [Function.comp, rho, Equiv.coe_fn_mk, rlo, rhoF]
    split_ifs <;> omega
  · intro x
    have := x.isLt
    simp only [Function.comp, rho, Equiv.coe_fn_mk, rhi, hs, rhoF]
    split_ifs <;> omega

/-- Reversal of rows and values. -/
theorem cnt_reflect (lo hi : Fin n → ℕ) (hl : ∀ i, lo i < n) :
    cnt lo hi = cnt (fun i => n - 1 - hi (Fin.rev i)) (fun i => n - 1 - lo (Fin.rev i)) := by
  unfold cnt
  apply Finset.card_bij (fun v _ => Fin.revPerm.trans (v.trans Fin.revPerm))
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    intro i
    have h := hv (Fin.rev i)
    have h2 := hl (Fin.rev i)
    have h3 := (v (Fin.rev i)).isLt
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  · intro a _ b _ h
    ext x
    have := congrArg (fun e : Equiv.Perm (Fin n) => e (Fin.rev x)) h
    simp at this; rw [this]
  · intro v hv
    refine ⟨Fin.revPerm.trans (v.trans Fin.revPerm), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hv ⊢
      intro i
      have h := hv (Fin.rev i)
      have h2 := hl i
      have h3 := (v (Fin.rev i)).isLt
      simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev, Fin.rev_rev] at h ⊢
      omega
    · ext x; simp

theorem rot_sym (n k : ℕ) (hk : k ≤ n) :
    cnt (rlo n k) (rhi n k) = cnt (rlo n (n - k)) (rhi n (n - k)) := by
  rw [cnt_reflect (rlo n k) (rhi n k) (fun i => by have := i.isLt; simp only [rlo]; split_ifs <;> omega)]
  congr 1
  · funext i; have := i.isLt; simp only [rlo, rhi, Fin.val_rev]; split_ifs <;> omega
  · funext i; have := i.isLt; simp only [rlo, rhi, Fin.val_rev]; split_ifs <;> omega

theorem rot_le (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    cnt (rlo n k) (rhi n k) ≤ cnt (rlo n (n / 2)) (rhi n (n / 2)) := by
  have up : ∀ d k, 1 ≤ k → k + d = n / 2 → cnt (rlo n k) (rhi n k) ≤ cnt (rlo n (n / 2)) (rhi n (n / 2)) := by
    intro d
    induction d with
    | zero => intro k _ h; rw [← h]; simp
    | succ d ih =>
      intro k hk h
      exact le_trans (chain n k hk (by omega)) (ih (k + 1) (by omega) (by omega))
  by_cases h : k ≤ n / 2
  · exact up (n / 2 - k) k hk (by omega)
  · rw [rot_sym n k (by omega)]
    exact up (n / 2 - (n - k)) (n - k) (by omega) (by omega)

/-! ## The odd exception -/

def hj (n m j : ℕ) (i : Fin n) : ℕ :=
  if i.val < j then i.val + m else if i.val = m then m + j else shi n m i

theorem sig_le (n m : ℕ) (hn : n = 2 * m + 1) :
    cnt (slo n m) (shi n m) ≤ cnt (rlo n (n / 2)) (rhi n (n / 2)) := by
  have st : ∀ j, j ≤ m → cnt (slo n m) (shi n m) ≤ cnt (slo n m) (hj n m j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have : hj n m 0 = shi n m := by
        funext x; simp only [hj, shi]; split_ifs <;> omega
      rw [this]
    | succ j ih =>
      intro hj1
      refine le_trans (ih (by omega)) ?_
      let a : Fin n := ⟨j, by omega⟩
      let b : Fin n := ⟨m, by omega⟩
      have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this; omega
      have h1 : slo n m a ≤ slo n m b := by simp only [slo, a, b]; split_ifs <;> omega
      have h2 : hj n m j b ≤ hj n m j a := by simp only [hj, shi, a, b]; split_ifs <;> omega
      have key := cnt_uncross (slo n m) (hj n m j) hab h1 h2
      have he : hj n m j ∘ Equiv.swap a b = hj n m (j + 1) := by
        funext x
        simp only [Function.comp]
        by_cases hxa : x = a
        · subst hxa; rw [Equiv.swap_apply_left]; simp only [hj, shi, a, b]; split_ifs <;> omega
        by_cases hxb : x = b
        · subst hxb; rw [Equiv.swap_apply_right]; simp only [hj, shi, a, b]; split_ifs <;> omega
        rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
        have hxa' : x.val ≠ j := fun h => hxa (Fin.ext h)
        have hxb' : x.val ≠ m := fun h => hxb (Fin.ext h)
        simp only [hj, shi]; split_ifs <;> omega
      rw [he] at key; exact key
  refine le_trans (st m le_rfl) (le_of_eq ?_)
  have hm : n / 2 = m := by omega
  rw [hm]
  congr 1
  · funext x; have := x.isLt; simp only [slo, rlo]; split_ifs <;> omega
  · funext x; have := x.isLt; simp only [hj, shi, rhi]; split_ifs <;> omega

/-! ## Zara's permutation `w_n` and the headline -/

/-- Zara's `w_n` with positions and values `0, …, n-1`: with `m = ⌊n/2⌋` it sends
`i ↦ i + m` when `i + m < n` and `i ↦ i + m - n` otherwise. In Zara's 1-based notation this is
`(m+1 m+2 … 2m 1 2 … m)` for `n = 2m` and `(m+1 m+2 … 2m+1 1 2 … m)` for `n = 2m+1`. -/
def w (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨if i.val + n / 2 < n then i.val + n / 2 else i.val + n / 2 - n,
    by have := i.isLt; split_ifs <;> omega⟩
  invFun j := ⟨if n / 2 ≤ j.val then j.val - n / 2 else j.val + n - n / 2,
    by have := j.isLt; split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext; have := i.isLt; simp only; split_ifs <;> first | omega | contradiction
  right_inv j := by
    apply Fin.ext; have := j.isLt; simp only; split_ifs <;> first | omega | contradiction

theorem w_board : blo (w n) = rlo n (n / 2) ∧ bhi (w n) = rhi n (n / 2) := by
  constructor
  · funext i; have := i.isLt; simp only [blo, rlo, w, Equiv.coe_fn_mk]; split_ifs <;> omega
  · funext i; have := i.isLt; simp only [bhi, rhi, w, Equiv.coe_fn_mk]; split_ifs <;> omega

theorem stuck_le (u : Equiv.Perm (Fin n)) (hu : Stuck u) (hn : 1 ≤ n) : seg u ≤ seg (w n) := by
  unfold seg
  rw [w_board.1, w_board.2]
  rcases stuck_board u hu hn with ⟨k, hk1, hk2, hl, hh⟩ | ⟨m, hm, hl, hh⟩
  · rw [hl, hh]; exact rot_le n k hk1 hk2
  · rw [hl, hh]; exact sig_le n m hm

theorem seg_le (u : Equiv.Perm (Fin n)) : seg u ≤ seg (w n) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : u = w 0 := Subsingleton.elim _ _
    rw [this]
  have main : ∀ d (u : Equiv.Perm (Fin n)), n * n * (n ^ 3 + 1) + n ^ 3 - P u = d →
      seg u ≤ seg (w n) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro u hd
      by_cases hs : Stuck u
      · exact stuck_le u hs hn
      · unfold Stuck at hs
        push_neg at hs
        obtain ⟨i, j, hij, h⟩ := hs
        have hm := move u hij h
        have hb := P_le (u * Equiv.swap i j)
        exact le_trans hm.1 (ih _ (by omega) _ rfl)
  exact main _ u rfl

/-- **Zara's observation (arXiv:1304.5798), proved.** For every `n` and every permutation `u`
of `Fin n`, the ℓ1-segment `[id, u] = {v : min(i, u i) ≤ v i ≤ max(i, u i) for all i}` has at
most as many elements as `[id, w_n]`. -/
theorem zara_conjecture (n : ℕ) (u : Equiv.Perm (Fin n)) :
    (univ.filter fun v : Equiv.Perm (Fin n) => ∀ i, min i (u i) ≤ v i ∧ v i ≤ max i (u i)).card
      ≤ (univ.filter fun v : Equiv.Perm (Fin n) =>
          ∀ i, min i (w n i) ≤ v i ∧ v i ≤ max i (w n i)).card := by
  have key : ∀ x : Equiv.Perm (Fin n),
      (univ.filter fun v : Equiv.Perm (Fin n) => ∀ i, min i (x i) ≤ v i ∧ v i ≤ max i (x i))
        = (univ.filter fun v : Equiv.Perm (Fin n) =>
            ∀ i, blo x i ≤ (v i).val ∧ (v i).val ≤ bhi x i) := by
    intro x
    apply Finset.filter_congr
    intro v _
    simp only [blo, bhi, Fin.le_iff_val_le_val, Fin.coe_min, Fin.coe_max]
  rw [key u, key (w n)]
  exact seg_le u

/-- The definition of the segment by distances agrees with the interval description. -/
theorem seg_iff (u v : Equiv.Perm (Fin n)) :
    (∑ i, Nat.dist i.val (v i).val) + (∑ i, Nat.dist (v i).val (u i).val)
        = ∑ i, Nat.dist i.val (u i).val
      ↔ ∀ i, min i (u i) ≤ v i ∧ v i ≤ max i (u i) := by
  rw [← Finset.sum_add_distrib]
  have tri : ∀ i, Nat.dist i.val (u i).val ≤ Nat.dist i.val (v i).val + Nat.dist (v i).val (u i).val :=
    fun i => Nat.dist.triangle_inequality _ _ _
  constructor
  · intro h i
    have heq := (Finset.sum_eq_sum_iff_of_le (fun i _ => tri i)).1 h.symm i (mem_univ i)
    simp only [Fin.le_iff_val_le_val, Fin.coe_min, Fin.coe_max]
    unfold Nat.dist at heq
    omega
  · intro h
    apply le_antisymm
    · apply Finset.sum_le_sum
      intro i _
      have := h i
      simp only [Fin.le_iff_val_le_val, Fin.coe_min, Fin.coe_max] at this
      unfold Nat.dist; omega
    · exact Finset.sum_le_sum fun i _ => tri i

end Zara
