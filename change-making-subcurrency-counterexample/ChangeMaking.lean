import Mathlib
open Finset

/-!
# Adamaszek–Adamaszek, Conjecture 7.6, is false

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0.

A currency is a finite set of coin values containing `1`. The greedy algorithm repeatedly takes
the largest coin not exceeding the remaining amount (`gc A x` is the number of coins it uses).
A currency is orderly if, for every amount `x`, every way of paying `x` with coins of `A` uses
at least `gc A x` coins.

For every `a ≥ 3`, `C_a = (1, 2, a, a+1, 2a, 2a+1, 3a, 4a)` is orderly (`Ca_orderly`); for every
`a ≥ 6`, its sub-currency `(1, 2, a, 2a+1)` is not (`sub_not_orderly`). Hence Conjecture 7.6
(`Conj76`) fails (`conj76_false`).
-/

namespace CM

/-- Number of coins used by the greedy algorithm. -/
def gc (A : Finset ℕ) (x : ℕ) : ℕ :=
  if h : (A.filter (fun d => 1 ≤ d ∧ d ≤ x)).sup id = 0 then 0
  else 1 + gc A (x - (A.filter (fun d => 1 ≤ d ∧ d ≤ x)).sup id)
termination_by x
decreasing_by
  have : (A.filter (fun d => 1 ≤ d ∧ d ≤ x)).sup id ≤ x :=
    Finset.sup_le (fun d hd => (Finset.mem_filter.1 hd).2.2)
  omega

/-- Greedy pays every amount with the fewest coins. -/
def Orderly (A : Finset ℕ) : Prop :=
  ∀ (x : ℕ) (l : List ℕ), (∀ c ∈ l, c ∈ A) → l.sum = x → gc A x ≤ l.length

lemma gc_step {A : Finset ℕ} {x c : ℕ} (hc : c ∈ A) (h1 : 1 ≤ c) (hx : c ≤ x)
    (hmax : ∀ d ∈ A, 1 ≤ d → d ≤ x → d ≤ c) : gc A x = 1 + gc A (x - c) := by
  have hs : (A.filter (fun d => 1 ≤ d ∧ d ≤ x)).sup id = c :=
    le_antisymm (Finset.sup_le fun d hd => by
        obtain ⟨h1, h2, h3⟩ := by simpa using hd
        exact hmax d h1 h2 h3)
      (Finset.le_sup (f := id) (by simp [hc, h1, hx]))
  rw [gc, hs, dif_neg (by omega)]

lemma gc_zero (A : Finset ℕ) : gc A 0 = 0 := by
  rw [gc]
  have : (A.filter (fun d => 1 ≤ d ∧ d ≤ 0)).sup id = 0 := by
    apply le_antisymm (Finset.sup_le fun d hd => by simp at hd; omega) (Nat.zero_le _)
  rw [dif_pos this]

/-- Amounts that only coins `1` and `2` can pay. -/
lemma gc_small {A : Finset ℕ} (h1 : 1 ∈ A) (h2 : 2 ∈ A) {x : ℕ}
    (hsm : ∀ d ∈ A, 1 ≤ d → d ≤ x → d ≤ 2) : gc A x = (x + 1) / 2 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.lt_or_ge x 2 with hx | hx
    · interval_cases x
      · simp [gc_zero]
      · rw [gc_step h1 le_rfl le_rfl (fun d hd e1 e2 => e2), Nat.sub_self, gc_zero]
    · rw [gc_step h2 (by norm_num) hx hsm, ih (x - 2) (by omega)
        (fun d hd e1 e2 => hsm d hd e1 (by omega))]
      omega

def Ca (a : ℕ) : Finset ℕ := {1, 2, a, a + 1, 2 * a, 2 * a + 1, 3 * a, 4 * a}

lemma dm {b k a : ℕ} (hb : b < a) : (b + k * a) / a = k ∧ (b + k * a) % a = b := by
  have a0 : 0 < a := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_right _ _ a0, Nat.div_eq_of_lt hb, zero_add]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

lemma sum_qr (a : ℕ) (l : List ℕ) :
    l.sum = (l.map (· / a)).sum * a + (l.map (· % a)).sum := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.sum_cons, List.map_cons]
    have := Nat.div_add_mod v a
    rw [ih]; nlinarith

lemma sum_w (a : ℕ) (P : ℕ → Prop) (hw : ∀ v, P v → v / a + 2 * (v % a) ≤ 4) (l : List ℕ)
    (hl : ∀ c ∈ l, P c) : (l.map (· / a)).sum + 2 * (l.map (· % a)).sum ≤ 4 * l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    have h1 := hw v (hl v (by simp))
    have h2 := ih (fun c hc => hl c (by simp [hc]))
    omega

/-- Weight lower bound: paying `q a + s` (`s < a`) needs `N` coins with `4N ≥ q + 2s`. -/
lemma lower (a : ℕ) (ha : 3 ≤ a) (l : List ℕ) (hl : ∀ c ∈ l, c ∈ Ca a) (q s : ℕ) (hs : s < a)
    (hsum : l.sum = q * a + s) : q + 2 * s ≤ 4 * l.length := by
  -- every coin `v = k a + b` has `k + 2 b ≤ 4`
  have hw : ∀ v, v ∈ Ca a → v / a + 2 * (v % a) ≤ 4 := by
    intro v hv
    simp only [Ca, mem_insert, mem_singleton] at hv
    rcases hv with h | h | h | h | h | h | h | h <;> rw [h]
    · have := dm (b := 1) (k := 0) (show 1 < a by omega)
      rw [show 1 + 0 * a = 1 by ring] at this; omega
    · have := dm (b := 2) (k := 0) (show 2 < a by omega)
      rw [show 2 + 0 * a = 2 by ring] at this; omega
    · have := dm (b := 0) (k := 1) (show 0 < a by omega)
      rw [show 0 + 1 * a = a by ring] at this; omega
    · have := dm (b := 1) (k := 1) (show 1 < a by omega)
      rw [show 1 + 1 * a = a + 1 by ring] at this; omega
    · have := dm (b := 0) (k := 2) (show 0 < a by omega)
      rw [show 0 + 2 * a = 2 * a by ring] at this; omega
    · have := dm (b := 1) (k := 2) (show 1 < a by omega)
      rw [show 1 + 2 * a = 2 * a + 1 by ring] at this; omega
    · have := dm (b := 0) (k := 3) (show 0 < a by omega)
      rw [show 0 + 3 * a = 3 * a by ring] at this; omega
    · have := dm (b := 0) (k := 4) (show 0 < a by omega)
      rw [show 0 + 4 * a = 4 * a by ring] at this; omega
  have hQT := sum_qr a l
  have hW := sum_w a _ hw l hl
  set Q := (l.map (· / a)).sum
  set T := (l.map (· % a)).sum
  rw [hsum] at hQT
  have hQq : Q ≤ q := by
    by_contra h; push_neg at h
    have : (q + 1) * a ≤ Q * a := Nat.mul_le_mul_right a h
    nlinarith
  obtain ⟨d, rfl⟩ : ∃ d, q = Q + d := ⟨q - Q, by omega⟩
  have hT : T = d * a + s := by nlinarith
  have : d ≤ d * a := Nat.le_mul_of_pos_right d (by omega)
  omega

/-- Greedy on `C_a` uses `⌈(q + 2s)/4⌉` coins for `q a + s`. -/
lemma gc_Ca (a : ℕ) (ha : 3 ≤ a) (q s : ℕ) (hs : s < a) :
    gc (Ca a) (q * a + s) = (q + 2 * s + 3) / 4 := by
  have h1 : 1 ∈ Ca a := by simp [Ca]
  have h2 : 2 ∈ Ca a := by simp [Ca]
  have mem : ∀ d ∈ Ca a, d = 1 ∨ d = 2 ∨ d = a ∨ d = a + 1 ∨ d = 2 * a ∨ d = 2 * a + 1 ∨
      d = 3 * a ∨ d = 4 * a := by
    intro d hd; simpa [Ca] using hd
  have small : ∀ y, y < a → gc (Ca a) y = (y + 1) / 2 := fun y hy =>
    gc_small h1 h2 (fun d hd e1 e2 => by rcases mem d hd with h | h | h | h | h | h | h | h <;> omega)
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.lt_or_ge q 4 with hq | hq
    · interval_cases q
      · simp only [zero_mul, zero_add]; rw [small s hs]; omega
      · rcases Nat.eq_zero_or_pos s with rfl | hs0
        · rw [gc_step (c := a) (by simp [Ca]) (by omega) (by omega)
            (fun d hd e1 e2 => by rcases mem d hd with h | h | h | h | h | h | h | h <;> omega)]
          simp [gc_zero]
        · rw [gc_step (c := a + 1) (by simp [Ca]) (by omega) (by omega)
            (fun d hd e1 e2 => by rcases mem d hd with h | h | h | h | h | h | h | h <;> omega),
            small _ (by omega)]
          omega
      · rcases Nat.eq_zero_or_pos s with rfl | hs0
        · rw [gc_step (c := 2 * a) (by simp [Ca]) (by omega) (by omega)
            (fun d hd e1 e2 => by rcases mem d hd with h | h | h | h | h | h | h | h <;> omega)]
          simp [gc_zero]
        · rw [gc_step (c := 2 * a + 1) (by simp [Ca]) (by omega) (by omega)
            (fun d hd e1 e2 => by rcases mem d hd with h | h | h | h | h | h | h | h <;> omega),
            small _ (by omega)]
          omega
      · rw [gc_step (c := 3 * a) (by simp [Ca]) (by omega) (by omega)
          (fun d hd e1 e2 => by rcases mem d hd with h | h | h | h | h | h | h | h <;> omega),
          small _ (by omega)]
        omega
    · rw [gc_step (c := 4 * a) (by simp [Ca]) (by omega) (by nlinarith)
        (fun d hd e1 e2 => by rcases mem d hd with h | h | h | h | h | h | h | h <;> omega)]
      have e : q * a + s - 4 * a = (q - 4) * a + s := by
        rw [Nat.sub_mul]; have : 4 * a ≤ q * a := Nat.mul_le_mul_right a hq; omega
      rw [e, ih (q - 4) (by omega)]
      omega

theorem Ca_orderly (a : ℕ) (ha : 3 ≤ a) : Orderly (Ca a) := by
  intro x l hl hsum
  have hx : x = (x / a) * a + x % a := (Nat.div_add_mod' x a).symm
  rw [hx, gc_Ca a ha _ _ (Nat.mod_lt _ (by omega))]
  have := lower a ha l hl (x / a) (x % a) (Nat.mod_lt _ (by omega)) (by rw [hsum, ← hx])
  omega

theorem sub_not_orderly (a : ℕ) (ha : 6 ≤ a) : ¬ Orderly {1, 2, a, 2 * a + 1} := by
  intro h
  have := h (3 * a) [a, a, a] (by simp) (by simp; ring)
  have mem : ∀ d ∈ ({1, 2, a, 2 * a + 1} : Finset ℕ), d = 1 ∨ d = 2 ∨ d = a ∨ d = 2 * a + 1 := by
    intro d hd; simpa using hd
  rw [gc_step (c := 2 * a + 1) (by simp) (by omega) (by omega)
    (fun d hd e1 e2 => by rcases mem d hd with h | h | h | h <;> omega),
    gc_small (by simp) (by simp)
      (fun d hd e1 e2 => by rcases mem d hd with h | h | h | h <;> omega)] at this
  simp at this; omega

/-- **Conjecture 7.6** (Adamaszek–Adamaszek): if `A = (1, a_1, …, a_k)` is orderly then
`(1, a_1, a_2, a_l)` is orderly for every `4 ≤ l ≤ k`. -/
def Conj76 : Prop :=
  ∀ A : List ℕ, A.Pairwise (· < ·) → A.head? = some 1 → Orderly A.toFinset →
    ∀ l, 4 ≤ l → l < A.length →
      Orderly {A.getD 0 0, A.getD 1 0, A.getD 2 0, A.getD l 0}

theorem conj76_false : ¬ Conj76 := by
  intro h
  have := h [1, 2, 6, 7, 12, 13, 18, 24] (by decide) rfl
    (by rw [show [1, 2, 6, 7, 12, 13, 18, 24].toFinset = Ca 6 by decide]; exact Ca_orderly 6 (by norm_num))
    5 (by norm_num) (by norm_num)
  exact sub_not_orderly 6 (by norm_num) (by simpa using this)

/-- The whole family, as a statement about lists: for every `a ≥ 6` the currency
`(1, 2, a, a+1, 2a, 2a+1, 3a, 4a)` is a counterexample with `l = 5`. -/
theorem family (a : ℕ) (ha : 6 ≤ a) :
    let A := [1, 2, a, a + 1, 2 * a, 2 * a + 1, 3 * a, 4 * a]
    A.Pairwise (· < ·) ∧ A.head? = some 1 ∧ Orderly A.toFinset ∧
      ¬ Orderly {A.getD 0 0, A.getD 1 0, A.getD 2 0, A.getD 5 0} := by
  intro A
  refine ⟨?_, rfl, ?_, ?_⟩
  · simp only [A, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil]
    constructorm* _ ∧ _ <;> first | omega | trivial | (intro x hx; simp at hx)
  · have : A.toFinset = Ca a := by ext x; simp [A, Ca]
    rw [this]; exact Ca_orderly a (by omega)
  · simpa [A] using sub_not_orderly a ha

end CM

#print axioms CM.conj76_false
#print axioms CM.family
