import Mathlib

namespace FibMatch

/-- DP state: counts of partial assignments by (slot i-1 used, slot i used):
 a = (0,0), b = (0,1), c = (1,0), d = (1,1). -/
structure V where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq

def step (v : V) : Bool → V
  | false => ⟨v.a + v.c, 0, v.b + v.d, 0⟩
  | true => ⟨v.a, v.a + v.c, v.a + v.b + v.c, v.b + v.d⟩

def vec (w : List Bool) : V := w.foldl step ⟨0, 0, 1, 0⟩

/-- number of complete assignments (top slot unused) -/
def Nw (w : List Bool) : ℕ := (vec w).a + (vec w).c

lemma vec_concat (w : List Bool) (x : Bool) : vec (w ++ [x]) = step (vec w) x := by
  simp [vec, List.foldl_append]

local notation "F" => Nat.fib

lemma fib3 (k : ℕ) : F (k+3) = F (k+2) + F (k+1) := by
  rw [show k+3 = (k+1)+2 by ring, Nat.fib_add_two]; ring

/-- global invariant -/
lemma inv_all (w : List Bool) :
    F (w.count true + 3) ≤ (vec w).a + (vec w).b + (vec w).c + (vec w).d + 1 ∧
    F (w.count true + 1) ≤ (vec w).a + (vec w).c ∧
    F (w.count true) ≤ (vec w).a + (vec w).b := by
  induction w using List.reverseRecOn with
  | nil => simp [vec, Nat.fib]
  | append_singleton w x ih =>
    rw [vec_concat]
    obtain ⟨h1, h2, h3⟩ := ih
    cases x with
    | false =>
      simp only [List.count_append, List.count_singleton, step]
      simp
      have := fib3 (w.count true)
      have := Nat.fib_add_two (n := w.count true)
      have := Nat.fib_le_fib_succ (n := w.count true)
      have := Nat.fib_le_fib_succ (n := w.count true + 1)
      refine ⟨by omega, by omega, by omega⟩
    | true =>
      simp only [List.count_append, step]
      simp
      have e1 := fib3 (w.count true + 1)
      have e2 := Nat.fib_add_two (n := w.count true)
      have e3 := fib3 (w.count true)
      refine ⟨?_, ?_, ?_⟩ <;> ring_nf at * <;> omega

end FibMatch

namespace FibMatch
local notation "F" => Nat.fib

lemma cnt_ff (w : List Bool) : (w ++ [false]).count false = w.count false + 1 ∧
    (w ++ [false]).count true = w.count true := by simp
lemma cnt_tt (w : List Bool) : (w ++ [true]).count false = w.count false ∧
    (w ++ [true]).count true = w.count true + 1 := by simp

lemma inv1 (w : List Bool) (h : 1 ≤ w.count false) :
    F (w.count true + 2) ≤ (vec w).a + (vec w).c ∧
    F (w.count true + 1) ≤ (vec w).a + (vec w).b ∧ 1 ≤ (vec w).a := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton w x ih =>
    rw [vec_concat]
    obtain ⟨g1, g2, g3⟩ := inv_all w
    have e1 := fib3 (w.count true)
    have e2 := Nat.fib_add_two (n := w.count true)
    have e3 := fib3 (w.count true + 1)
    have m1 := Nat.fib_le_fib_succ (n := w.count true)
    have m2 := Nat.fib_le_fib_succ (n := w.count true + 1)
    have f1 : 1 ≤ F (w.count true + 1) := Nat.fib_pos.mpr (by omega)
    cases x with
    | false =>
      obtain ⟨c1, c2⟩ := cnt_ff w
      rw [c2]; simp only [step]
      refine ⟨by omega, by omega, by omega⟩
    | true =>
      obtain ⟨c1, c2⟩ := cnt_tt w
      rw [c1] at h; rw [c2]; simp only [step]
      obtain ⟨h1, h2, h3⟩ := ih h
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      refine ⟨by omega, by omega, by omega⟩

lemma inv2 (w : List Bool) (h : 2 ≤ w.count false) :
    F (w.count true + 3) ≤ (vec w).a + (vec w).c + 1 ∧
    F (w.count true + 2) ≤ (vec w).a + (vec w).b ∧ 1 ≤ (vec w).a := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton w x ih =>
    rw [vec_concat]
    obtain ⟨g1, g2, g3⟩ := inv_all w
    have e1 := fib3 (w.count true)
    have e2 := Nat.fib_add_two (n := w.count true)
    have e3 := fib3 (w.count true + 1)
    have m1 := Nat.fib_le_fib_succ (n := w.count true)
    have m2 := Nat.fib_le_fib_succ (n := w.count true + 1)
    have f1 : 1 ≤ F (w.count true + 1) := Nat.fib_pos.mpr (by omega)
    cases x with
    | false =>
      obtain ⟨c1, c2⟩ := cnt_ff w
      rw [c1] at h; rw [c2]; simp only [step]
      have := inv1 w (by omega)
      refine ⟨by omega, by omega, by omega⟩
    | true =>
      obtain ⟨c1, c2⟩ := cnt_tt w
      rw [c1] at h; rw [c2]; simp only [step]
      obtain ⟨h1, h2, h3⟩ := ih h
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      refine ⟨by omega, by omega, by omega⟩

/-- exactly one free position -/
lemma invZ1 (w : List Bool) (h : w.count false = 1) :
    F (w.count true + 2) + F (w.count true) ≤ (vec w).a + (vec w).c + 1 ∧
    F (w.count true + 3) + F (w.count true + 1) ≤
      (vec w).a + (vec w).c + (vec w).a + (vec w).b + 1 ∧ 1 ≤ (vec w).a := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton w x ih =>
    rw [vec_concat]
    obtain ⟨g1, g2, g3⟩ := inv_all w
    have e1 := fib3 (w.count true)
    have e2 := Nat.fib_add_two (n := w.count true)
    have e3 := fib3 (w.count true + 1)
    have e4 := fib3 (w.count true + 2)
    have m1 := Nat.fib_le_fib_succ (n := w.count true)
    have m2 := Nat.fib_le_fib_succ (n := w.count true + 1)
    have f1 : 1 ≤ F (w.count true + 1) := Nat.fib_pos.mpr (by omega)
    cases x with
    | false =>
      obtain ⟨c1, c2⟩ := cnt_ff w
      rw [c2]; simp only [step]
      refine ⟨by omega, by omega, by omega⟩
    | true =>
      obtain ⟨c1, c2⟩ := cnt_tt w
      rw [c1] at h; rw [c2]; simp only [step]
      obtain ⟨h1, h2, h3⟩ := ih h
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      refine ⟨by omega, by omega, by omega⟩

lemma vec_rep (k : ℕ) :
    vec (List.replicate k true) = ⟨0, F k, F (k+1), F (k+1) - 1⟩ := by
  induction k with
  | zero => simp [vec]
  | succ k ih =>
    rw [List.replicate_succ', vec_concat, ih]
    have e2 : F (k+1+1) = F k + F (k+1) := Nat.fib_add_two
    have f1 : 1 ≤ F (k + 1) := Nat.fib_pos.mpr (by omega)
    have f2 : 1 ≤ F (k + 1 + 1) := Nat.fib_pos.mpr (by omega)
    simp only [step, V.mk.injEq]
    refine ⟨trivial, by ring, ?_, ?_⟩ <;> omega

end FibMatch


namespace FibMatch

def OK {n : ℕ} (P : Fin n → Bool) (d : Fin n → Fin 3) : Prop :=
  (∀ v, P v = false → d v = 1) ∧ (∀ v, P v = true → 1 ≤ (v : ℕ) + d v) ∧
  (∀ u v, P u = true → P v = true → (u : ℕ) + d u = v + d v → u = v)

def stA {n : ℕ} (P : Fin n → Bool) (d : Fin n → Fin 3) : Prop :=
  n = 0 ∨ ∃ v, P v = true ∧ (v : ℕ) + d v = n
def stB {n : ℕ} (P : Fin n → Bool) (d : Fin n → Fin 3) : Prop :=
  ∃ v, P v = true ∧ (v : ℕ) + d v = n + 1

instance {n} (P : Fin n → Bool) (d : Fin n → Fin 3) : Decidable (OK P d) := by
  unfold OK; infer_instance
instance {n} (P : Fin n → Bool) (d : Fin n → Fin 3) : Decidable (stA P d) := by
  unfold stA; infer_instance
instance {n} (P : Fin n → Bool) (d : Fin n → Fin 3) : Decidable (stB P d) := by
  unfold stB; infer_instance

lemma ok_snoc {n : ℕ} (P : Fin n → Bool) (x : Bool) (d : Fin n → Fin 3) (c : Fin 3) :
    OK (Fin.snoc P x : Fin (n+1) → Bool) (Fin.snoc d c) ↔
      OK P d ∧ (x = false → c = 1) ∧
      (x = true → 1 ≤ n + (c : ℕ) ∧ ∀ v, P v = true → (v : ℕ) + d v ≠ n + c) := by
  unfold OK
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun v hv => ?_, fun v hv => ?_, fun u v hu hv e => ?_⟩, fun hx => ?_, fun hx => ⟨?_, fun v hv e => ?_⟩⟩
    · have := h1 v.castSucc (by simpa using hv); simpa using this
    · have := h2 v.castSucc (by simpa using hv); simpa using this
    · have := h3 u.castSucc v.castSucc (by simpa using hu) (by simpa using hv) (by simpa using e)
      exact Fin.castSucc_injective _ this
    · have := h1 (Fin.last n) (by simpa using hx); simpa using this
    · have := h2 (Fin.last n) (by simpa using hx); simpa using this
    · have := h3 v.castSucc (Fin.last n) (by simpa using hv) (by simpa using hx) (by simpa using e)
      have := congrArg Fin.val this; simp at this; omega
  · rintro ⟨⟨h1, h2, h3⟩, h1', h4⟩
    refine ⟨fun v => ?_, fun v => ?_, fun u v => ?_⟩
    · refine Fin.lastCases ?_ (fun v hv => ?_) v
      · intro hv; simp at hv ⊢; exact h1' hv
      · simp at hv ⊢; exact h1 v hv
    · refine Fin.lastCases ?_ (fun v hv => ?_) v
      · intro hv; simp at hv ⊢; exact (h4 hv).1
      · simp at hv ⊢; exact h2 v hv
    · refine Fin.lastCases ?_ (fun u => ?_) u <;> refine Fin.lastCases ?_ (fun v => ?_) v
      · intros; rfl
      · intro hu hv e; simp at hu hv e
        exact absurd e.symm ((h4 hu).2 v hv)
      · intro hu hv e; simp at hu hv e
        exact absurd e ((h4 hv).2 u hu)
      · intro hu hv e; simp at hu hv e
        rw [h3 u v hu hv e]

lemma stA_snoc {n : ℕ} (P : Fin n → Bool) (x : Bool) (d : Fin n → Fin 3) (c : Fin 3) :
    stA (Fin.snoc P x : Fin (n+1) → Bool) (Fin.snoc d c) ↔ stB P d ∨ (x = true ∧ (c : ℕ) = 1) := by
  unfold stA stB
  simp only [Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
    Fin.val_last]
  constructor
  · rintro (h | h | ⟨hx, e⟩)
    · omega
    · exact Or.inl h
    · exact Or.inr ⟨hx, by omega⟩
  · rintro (h | ⟨hx, e⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hx, by omega⟩)

lemma stB_snoc {n : ℕ} (P : Fin n → Bool) (x : Bool) (d : Fin n → Fin 3) (c : Fin 3) :
    stB (Fin.snoc P x : Fin (n+1) → Bool) (Fin.snoc d c) ↔ (x = true ∧ (c : ℕ) = 2) := by
  unfold stB
  simp only [Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
    Fin.val_last]
  constructor
  · rintro (⟨v, hv, e⟩ | ⟨hx, e⟩)
    · have := v.isLt; have := (d v).isLt; omega
    · exact ⟨hx, by omega⟩
  · rintro ⟨hx, e⟩; exact Or.inr ⟨hx, by omega⟩

def trans (s : Bool × Bool) (x : Bool) (c : Fin 3) : Option (Bool × Bool) :=
  match x with
  | false => if c = 1 then some (s.2, false) else none
  | true => if c = 0 then (if s.1 then none else some (s.2, false))
            else if c = 1 then (if s.2 then none else some (true, false))
            else some (s.2, true)

def st {n} (P : Fin n → Bool) (d : Fin n → Fin 3) : Bool × Bool := (decide (stA P d), decide (stB P d))

lemma step_ok {n : ℕ} (P : Fin n → Bool) (x : Bool) (d : Fin n → Fin 3) (c : Fin 3)
    (s' : Bool × Bool) :
    (OK (Fin.snoc P x : Fin (n+1) → Bool) (Fin.snoc d c) ∧
      st (Fin.snoc P x : Fin (n+1) → Bool) (Fin.snoc d c) = s') ↔
    (OK P d ∧ trans (st P d) x c = some s') := by
  have hA := stA_snoc P x d c
  have hB := stB_snoc P x d c
  rw [ok_snoc]
  unfold st
  -- reduce the "no clash with old images" condition to the state
  have key : OK P d → x = true → ((1 ≤ n + (c : ℕ) ∧ ∀ v, P v = true → (v : ℕ) + d v ≠ n + c) ↔
      ((c : ℕ) = 0 → ¬ stA P d) ∧ ((c : ℕ) = 1 → ¬ stB P d)) := by
    intro hok hx
    unfold stA stB
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · rintro (h0 | ⟨v, hv, e⟩)
        · omega
        · exact h2 v hv (by omega)
      · rintro ⟨v, hv, e⟩; exact h2 v hv (by omega)
    · rintro ⟨h1, h2⟩
      refine ⟨?_, fun v hv e => ?_⟩
      · by_contra h; exact h1 (by omega) (Or.inl (by omega))
      · have := (d v).isLt; have := v.isLt; have := c.isLt
        rcases (show (c : ℕ) = 0 ∨ (c : ℕ) = 1 ∨ (c : ℕ) = 2 by omega) with hc | hc | hc
        · exact h1 hc (Or.inr ⟨v, hv, by omega⟩)
        · exact h2 hc ⟨v, hv, by omega⟩
        · omega
  constructor
  · rintro ⟨⟨hok, hx1, hx2⟩, hs⟩
    refine ⟨hok, ?_⟩
    rw [← hs]
    cases x with
    | false =>
      have hc := hx1 rfl
      subst hc
      simp [trans, hA, hB]
    | true =>
      have k := (key hok rfl).1 (hx2 rfl)
      fin_cases c <;> simp_all [trans]
  · rintro ⟨hok, ht⟩
    cases x with
    | false =>
      simp only [trans] at ht
      split_ifs at ht with hc
      · subst hc
        refine ⟨⟨hok, fun _ => rfl, by simp⟩, ?_⟩
        simp only [Option.some.injEq] at ht
        rw [← ht]; simp [hA, hB]
    | true =>
      refine ⟨⟨hok, by simp, fun _ => (key hok rfl).2 ?_⟩, ?_⟩
      · fin_cases c <;> simp_all [trans]
      · fin_cases c <;> simp_all [trans]


def comp (v : V) : Bool × Bool → ℕ
  | (false, false) => v.a
  | (false, true) => v.b
  | (true, false) => v.c
  | (true, true) => v.d

def cnt {n} (P : Fin n → Bool) (s : Bool × Bool) : ℕ :=
  (Finset.univ.filter fun d : Fin n → Fin 3 => OK P d ∧ st P d = s).card

lemma comp_step (v : V) (x : Bool) (s' : Bool × Bool) :
    comp (step v x) s' = ∑ c : Fin 3, ∑ s : Bool × Bool,
      if trans s x c = some s' then comp v s else 0 := by
  rcases s' with ⟨a, b⟩
  cases x <;> cases a <;> cases b <;>
    simp [comp, step, trans, Fin.sum_univ_three, Fintype.sum_prod_type] <;> ring

lemma cnt_snoc {n} (P : Fin n → Bool) (x : Bool) (s' : Bool × Bool) :
    cnt (Fin.snoc P x : Fin (n+1) → Bool) s' = ∑ c : Fin 3, ∑ s : Bool × Bool,
      if trans s x c = some s' then cnt P s else 0 := by
  unfold cnt
  rw [← Finset.card_map (Fin.snocEquiv (fun _ => Fin 3)).symm.toEmbedding]
  have : (Finset.map (Fin.snocEquiv fun _ => Fin 3).symm.toEmbedding
      (Finset.univ.filter fun d : Fin (n+1) → Fin 3 =>
        OK (Fin.snoc P x : Fin (n+1) → Bool) d ∧ st (Fin.snoc P x : Fin (n+1) → Bool) d = s')) =
      Finset.univ.filter (fun q : Fin 3 × (Fin n → Fin 3) =>
        OK P q.2 ∧ trans (st P q.2) x q.1 = some s') := by
    ext ⟨c, d⟩
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.symm_symm, Fin.snocEquiv_apply]
    exact step_ok P x d c s'
  rw [this, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp only [Finset.card_filter]
  symm
  calc (∑ s : Bool × Bool, if trans s x c = some s' then
          ∑ i : Fin n → Fin 3, (if OK P i ∧ st P i = s then 1 else 0) else 0)
      = ∑ s : Bool × Bool, ∑ i : Fin n → Fin 3,
          (if trans s x c = some s' ∧ OK P i ∧ st P i = s then 1 else 0) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        split_ifs with h
        · refine Finset.sum_congr rfl (fun i _ => ?_); simp [h]
        · symm; refine Finset.sum_eq_zero (fun i _ => ?_); simp [h]
    _ = ∑ i : Fin n → Fin 3, ∑ s : Bool × Bool,
          (if trans s x c = some s' ∧ OK P i ∧ st P i = s then 1 else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_eq_single (st P i)]
        · by_cases h1 : OK P i <;> by_cases h2 : trans (st P i) x c = some s' <;> simp [h1, h2]
        · intro b _ hb; simp [Ne.symm hb]
        · simp

theorem comp_vec : ∀ (n : ℕ) (P : Fin n → Bool) (s : Bool × Bool),
    comp (vec (List.ofFn P)) s = cnt P s := by
  intro n
  induction n with
  | zero =>
    intro P s
    rcases s with ⟨a, b⟩
    have hP : P = Fin.elim0 := funext (fun i => i.elim0)
    subst hP
    have hu : (Finset.univ : Finset (Fin 0 → Fin 3)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact funext (fun i => i.elim0)
    have hok : OK (Fin.elim0 : Fin 0 → Bool) Fin.elim0 := by
      refine ⟨fun v => v.elim0, fun v => v.elim0, fun u => u.elim0⟩
    have hst : st (Fin.elim0 : Fin 0 → Bool) Fin.elim0 = (true, false) := by
      simp [st, stA, stB]
    unfold cnt
    rw [hu, Finset.filter_singleton]
    cases a <;> cases b <;> simp [hok, hst, vec, comp]
  | succ n ih =>
    intro P s
    rw [List.ofFn_succ', List.concat_eq_append, vec_concat, comp_step]
    have hP : P = Fin.snoc (fun i => P i.castSucc) (P (Fin.last n)) := (Fin.snoc_init_self P).symm
    conv_rhs => rw [hP]
    rw [cnt_snoc]
    simp only [ih]

end FibMatch


namespace FibMatch

/-- Knuth's search: level `k` of the tree for the order `p` consists of the assignments of mates
`g i` to `p₁, …, p_k` (here `p (castLE i)`, 0-based values) such that each mate is the element
itself or a neighbour, and no value is used twice (the rejection rule). -/
def nodes {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) : Finset (Fin k → Fin n) :=
  Finset.univ.filter fun g => Function.Injective g ∧
    ∀ i : Fin k, (g i : ℕ) ≤ p (Fin.castLE hk i) + 1 ∧ (p (Fin.castLE hk i) : ℕ) ≤ g i + 1

/-- total number of nodes of the search tree, levels `0, …, n` -/
def treeSize {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  ∑ k : Fin (n + 1), (nodes p k (Nat.lt_succ_iff.mp k.isLt)).card

/-- membership word of the level set `{p₁,…,p_k}` -/
def lev {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) : Fin n → Bool :=
  fun v => decide ((p.symm v : ℕ) < k)

lemma pc {n : ℕ} (p : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) (v : Fin n)
    (h : (p.symm v : ℕ) < k) : p (Fin.castLE hk ⟨(p.symm v : ℕ), h⟩) = v := by
  rw [show Fin.castLE hk ⟨(p.symm v : ℕ), h⟩ = p.symm v from Fin.ext rfl]; simp

lemma nodes_card {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    (nodes p k hk).card =
      (Finset.univ.filter fun d : Fin n → Fin 3 => OK (lev p k) d ∧ ¬ stB (lev p k) d).card := by
  classical
  have hp1 : ∀ i : Fin k, p.symm (p (Fin.castLE hk i)) = Fin.castLE hk i := fun i => by simp
  refine Finset.card_bij'
    (fun g _ => fun v => if h : (p.symm v : ℕ) < k then
        ⟨(g ⟨p.symm v, h⟩ : ℕ) + 1 - v, by
          have := (Finset.mem_filter.mp ‹g ∈ nodes p k hk›).2.2 ⟨p.symm v, h⟩
          have e : p (Fin.castLE hk ⟨(p.symm v : ℕ), h⟩) = v := by
            rw [show Fin.castLE hk ⟨(p.symm v : ℕ), h⟩ = p.symm v from Fin.ext rfl]; simp
          rw [e] at this; omega⟩ else 1)
    (fun d hd => fun i => ⟨(p (Fin.castLE hk i) : ℕ) + d (p (Fin.castLE hk i)) - 1, by
        obtain ⟨⟨_, _, _⟩, hB⟩ := And.intro (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2
        have hv : lev p k (p (Fin.castLE hk i)) = true := by simp [lev]
        have h3 := (d (p (Fin.castLE hk i))).isLt
        have hl := (p (Fin.castLE hk i)).isLt
        by_contra hc
        exact hB ⟨_, hv, by omega⟩⟩)
    ?_ ?_ ?_ ?_
  · -- membership of the image
    intro g hg
    obtain ⟨hinj, hcl⟩ := (Finset.mem_filter.mp hg).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨fun v hv => ?_, fun v hv => ?_, fun u v hu hv e => ?_⟩, ?_⟩
    · have : ¬ (p.symm v : ℕ) < k := by simpa [lev] using hv
      simp [this]
    · have h : (p.symm v : ℕ) < k := by simpa [lev] using hv
      have := hcl ⟨p.symm v, h⟩; rw [pc p hk v h] at this
      simp only [h, dite_eq_left]; omega
    · have h1 : (p.symm u : ℕ) < k := by simpa [lev] using hu
      have h2 : (p.symm v : ℕ) < k := by simpa [lev] using hv
      have c1 := hcl ⟨p.symm u, h1⟩; rw [pc p hk u h1] at c1
      have c2 := hcl ⟨p.symm v, h2⟩; rw [pc p hk v h2] at c2
      simp only [h1, h2, dite_eq_left] at e
      have : g ⟨p.symm u, h1⟩ = g ⟨p.symm v, h2⟩ := Fin.ext (by omega)
      have := hinj this
      simp only [Fin.mk.injEq, Fin.val_inj] at this
      simpa using this
    · rintro ⟨v, hv, e⟩
      have h : (p.symm v : ℕ) < k := by simpa [lev] using hv
      have := hcl ⟨p.symm v, h⟩; rw [pc p hk v h] at this
      simp only [h, dite_eq_left] at e
      have := (g ⟨p.symm v, h⟩).isLt
      omega
  · intro d hd
    obtain ⟨⟨h1, h2, h3⟩, hB⟩ := (Finset.mem_filter.mp hd).2
    simp only [nodes, Finset.mem_filter, Finset.mem_univ, true_and]
    have hv : ∀ i : Fin k, lev p k (p (Fin.castLE hk i)) = true := fun i => by simp [lev]
    refine ⟨fun i j e => ?_, fun i => ?_⟩
    · simp only [Fin.mk.injEq] at e
      have l1 := h2 _ (hv i); have l2 := h2 _ (hv j)
      have := h3 _ _ (hv i) (hv j) (by omega)
      have := p.injective this
      exact Fin.castLE_injective hk this
    · have := (d (p (Fin.castLE hk i))).isLt
      have := h2 _ (hv i)
      constructor <;> omega
  · intro g hg
    obtain ⟨hinj, hcl⟩ := (Finset.mem_filter.mp hg).2
    funext i
    apply Fin.ext
    have hi : (p.symm (p (Fin.castLE hk i)) : ℕ) < k := by simp
    have := hcl i
    simp only [hi, dite_eq_left]
    have e : (⟨(p.symm (p (Fin.castLE hk i)) : ℕ), hi⟩ : Fin k) = i := Fin.ext (by simp)
    rw [e]; omega
  · intro d hd
    obtain ⟨⟨h1, h2, h3⟩, hB⟩ := (Finset.mem_filter.mp hd).2
    funext v
    by_cases h : (p.symm v : ℕ) < k
    · simp only [h, dite_eq_left]
      apply Fin.ext
      have hv : lev p k v = true := by simp [lev, h]
      have := h2 v hv
      simp only [pc p hk v h]; omega
    · simp only [h, dif_neg, not_false_eq_true]
      exact (h1 v (by simp [lev, h])).symm

end FibMatch


namespace FibMatch
local notation "F" => Nat.fib

lemma Nw_ofFn {n} (P : Fin n → Bool) :
    Nw (List.ofFn P) = (Finset.univ.filter fun d : Fin n → Fin 3 => OK P d ∧ ¬ stB P d).card := by
  have h1 := comp_vec n P (false, false)
  have h2 := comp_vec n P (true, false)
  simp only [comp] at h1 h2
  unfold Nw; rw [h1, h2]; unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext d
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, st, Prod.mk.injEq]
    by_cases hA : stA P d <;> by_cases hB : stB P d <;> simp [hA, hB]
  · rw [Finset.disjoint_filter]; intro d _ h h'
    rw [h.2] at h'; simp at h'

lemma level_card {n} (p : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    (nodes p k hk).card = Nw (List.ofFn (lev p k)) := by
  rw [nodes_card, Nw_ofFn]

lemma lev_true {n} (p : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    (List.ofFn (lev p k)).count true = k := by
  rw [List.count_ofFn]
  have : (Finset.univ.filter fun v : Fin n => lev p k v = true) =
      (Finset.univ.filter fun i : Fin n => (i : ℕ) < k).map p.toEmbedding := by
    ext v; simp only [lev, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map_equiv]
  rw [this, Finset.card_map, Fin.card_filter_val_lt]; omega

lemma lev_false {n} (p : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    (List.ofFn (lev p k)).count false = n - k := by
  have h := lev_true p k hk
  rw [List.count_ofFn] at h ⊢
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun v : Fin n => lev p k v = true)
  simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at this
  omega

/-- the per-level lower bound -/
def lb (n k : ℕ) : ℕ :=
  if k + 2 ≤ n then F (k + 3) - 1 else if k + 1 = n then F (k + 2) + F k - 1 else F (k + 1)

lemma level_lb {n} (p : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    lb n k ≤ (nodes p k hk).card := by
  rw [level_card]
  have ht := lev_true p k hk
  have hf := lev_false p k hk
  unfold lb Nw
  split_ifs with h1 h2
  · have := inv2 (List.ofFn (lev p k)) (by omega); rw [ht] at this; omega
  · have := invZ1 (List.ofFn (lev p k)) (by omega); rw [ht] at this; omega
  · have := (inv_all (List.ofFn (lev p k))).2.1; rw [ht] at this; omega

def lowerSum (n : ℕ) : ℕ := ∑ k : Fin (n + 1), lb n k

theorem treeSize_ge {n} (p : Equiv.Perm (Fin n)) : lowerSum n ≤ treeSize p :=
  Finset.sum_le_sum (fun k _ => level_lb p k _)

end FibMatch

namespace FibMatch
local notation "F" => Nat.fib

lemma sum_fib3 (j : ℕ) : (∑ k : Fin j, (F ((k : ℕ) + 3) - 1)) + j + 3 = F (j + 4) := by
  induction j with
  | zero => simp; rfl
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have e : F (j + 1 + 4) = F (j + 4) + F (j + 3) := by
      rw [show j + 1 + 4 = (j + 3) + 2 by ring, Nat.fib_add_two]; ring_nf
    have f : 1 ≤ F (j + 3) := Nat.fib_pos.mpr (by omega)
    omega

theorem lowerSum_closed (m : ℕ) :
    lowerSum (m + 2) + (m + 2) + 3 = F (m + 5) + 2 * F (m + 3) + F (m + 1) := by
  unfold lowerSum
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have h1 : ∀ k : Fin (m + 1), lb (m + 2) k = F ((k : ℕ) + 3) - 1 := by
    intro k; unfold lb; rw [if_pos (by omega)]
  have h2 : lb (m + 2) (m + 1) = F (m + 3) + F (m + 1) - 1 := by
    unfold lb; rw [if_neg (by omega), if_pos (by omega)]
  have h3 : lb (m + 2) (m + 2) = F (m + 3) := by
    unfold lb; rw [if_neg (by omega), if_neg (by omega)]
  simp only [h1, h2, h3]
  have := sum_fib3 (m + 1)
  have e : F (m + 1 + 4) = F (m + 5) := rfl
  have f : 1 ≤ F (m + 3) := Nat.fib_pos.mpr (by omega)
  omega

lemma zeros_tail (w : List Bool) (j : ℕ) :
    (vec (w ++ List.replicate (j + 1) false)).a + (vec (w ++ List.replicate (j + 1) false)).c =
      (vec w).a + (vec w).b + (vec w).c + (vec w).d ∧
    (vec (w ++ List.replicate (j + 1) false)).b = 0 ∧
    (vec (w ++ List.replicate (j + 1) false)).d = 0 := by
  induction j with
  | zero => simp [vec_concat, step]; ring
  | succ j ih =>
    rw [List.replicate_succ', ← List.append_assoc, vec_concat]
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [step]; refine ⟨by omega, by simp, by simp⟩

lemma Nw_init (k j : ℕ) : Nw (List.replicate k true ++ List.replicate (j + 1) false) = F (k + 3) - 1 := by
  unfold Nw; rw [(zeros_tail _ j).1, vec_rep]
  have e : F (k + 3) = F (k + 2) + F (k + 1) := fib3 k
  have e2 : F (k + 2) = F k + F (k + 1) := Nat.fib_add_two
  have f : 1 ≤ F (k + 1) := Nat.fib_pos.mpr (by omega)
  simp only; omega

lemma Nw_last (m : ℕ) : Nw (List.replicate m true ++ [false, true]) = F (m + 3) + F (m + 1) - 1 := by
  unfold Nw
  rw [show List.replicate m true ++ [false, true] = (List.replicate m true ++ [false]) ++ [true] by simp,
    vec_concat, vec_concat, vec_rep]
  have e : F (m + 3) = F (m + 2) + F (m + 1) := fib3 m
  have e2 : F (m + 2) = F m + F (m + 1) := Nat.fib_add_two
  have f : 1 ≤ F (m + 1) := Nat.fib_pos.mpr (by omega)
  simp only [step]; omega

lemma Nw_full (N : ℕ) : Nw (List.replicate N true) = F (N + 1) := by
  unfold Nw; rw [vec_rep]; simp

end FibMatch

namespace FibMatch
local notation "F" => Nat.fib

/-- the minimising order `1 2 … (n-2) n (n-1)` (0-based: swap the last two) -/
def pstar (m : ℕ) : Equiv.Perm (Fin (m + 2)) := Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩

lemma pstar_val (m : ℕ) (v : Fin (m + 2)) :
    ((pstar m).symm v : ℕ) = if (v : ℕ) = m then m + 1 else if (v : ℕ) = m + 1 then m else v := by
  unfold pstar
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 <;> simp_all [Fin.ext_iff]

lemma word_init (N k : ℕ) (hk : k ≤ N) :
    List.ofFn (fun v : Fin N => decide ((v : ℕ) < k)) =
      List.replicate k true ++ List.replicate (N - k) false := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_append, List.length_replicate,
      List.getElem_replicate]
    split_ifs with h <;> simp [h]

lemma pstar_level_card (m : ℕ) (k : ℕ) (hk : k ≤ m + 2) :
    (nodes (pstar m) k hk).card = lb (m + 2) k := by
  rw [level_card]
  unfold lb
  split_ifs with h1 h2
  · have e : lev (pstar m) k = fun v : Fin (m + 2) => decide ((v : ℕ) < k) := by
      funext v; simp only [lev, pstar_val]
      split_ifs <;> simp_all <;> omega
    rw [e, word_init _ _ hk, show m + 2 - k = (m + 1 - k) + 1 by omega, Nw_init]
  · have e : List.ofFn (lev (pstar m) k) = List.replicate m true ++ [false, true] := by
      apply List.ext_getElem
      · simp
      · intro i h3 h4
        simp only [List.getElem_ofFn, lev, pstar_val, List.getElem_append, List.length_replicate,
          List.getElem_replicate]
        simp only [List.length_ofFn] at h3
        split_ifs <;> simp_all <;> omega
    rw [e, Nw_last]
    have : k = m + 1 := by omega
    subst this
    have e2 : F (m + 1 + 2) = F (m + 3) := rfl
    rw [e2]
  · have hk2 : k = m + 2 := by omega
    subst hk2
    have e : List.ofFn (lev (pstar m) (m + 2)) = List.replicate (m + 2) true := by
      apply List.ext_getElem
      · simp
      · intro i h3 h4
        simp only [List.getElem_ofFn, lev, List.getElem_replicate, decide_eq_true_eq]
        exact ((pstar m).symm _).isLt
    rw [e, Nw_full]

theorem treeSize_pstar (m : ℕ) : treeSize (pstar m) = lowerSum (m + 2) := by
  unfold treeSize lowerSum
  exact Finset.sum_congr rfl (fun k _ => pstar_level_card m k _)

/-- **Answer to Knuth's first question.** For every `n = m + 2 ≥ 2`, every order of the search has
at least `F(n+3) + 2F(n+1) + F(n-1) - n - 3` nodes, and the order `1 2 … (n-2) n (n-1)` attains it. -/
theorem knuth_min (m : ℕ) :
    (∀ p : Equiv.Perm (Fin (m + 2)),
      F (m + 5) + 2 * F (m + 3) + F (m + 1) ≤ treeSize p + (m + 2) + 3) ∧
    treeSize (pstar m) + (m + 2) + 3 = F (m + 5) + 2 * F (m + 3) + F (m + 1) := by
  refine ⟨fun p => ?_, ?_⟩
  · have := treeSize_ge p; have := lowerSum_closed m; omega
  · rw [treeSize_pstar]; exact lowerSum_closed m

end FibMatch

namespace FibMatch
local notation "F" => Nat.fib

lemma id_level_card (m k : ℕ) (hk : k ≤ m + 2) :
    (nodes (Equiv.refl (Fin (m + 2))) k hk).card = lb (m + 2) k + if k = m + 1 then F m else 0 := by
  rw [level_card]
  have e : lev (Equiv.refl (Fin (m + 2))) k = fun v : Fin (m + 2) => decide ((v : ℕ) < k) := by
    funext v; rfl
  rw [e, word_init _ _ hk]
  unfold lb
  by_cases h : k = m + 2
  · subst h; simp [Nw_full]
  · rw [show m + 2 - k = (m + 1 - k) + 1 by omega, Nw_init]
    split_ifs with h1 h2 h3 <;> try omega
    · obtain rfl : k = m + 1 := by omega
      have e1 : F (m + 1 + 3) = F (m + 3) + F (m + 2) := fib3 (m + 1)
      have e2 : F (m + 2) = F m + F (m + 1) := Nat.fib_add_two
      have e3 : F (m + 1 + 2) = F (m + 3) := rfl
      have f : 1 ≤ F (m + 1) := Nat.fib_pos.mpr (by omega)
      rw [e3]; omega

/-- The identity order (Knuth's problem 1) exceeds the minimum by exactly `F (n-2)`;
so for `n ≥ 3` it is not minimal. -/
theorem treeSize_id (m : ℕ) :
    treeSize (Equiv.refl (Fin (m + 2))) = treeSize (pstar m) + F m := by
  rw [treeSize_pstar]
  unfold treeSize lowerSum
  rw [Finset.sum_congr rfl (fun (k : Fin (m + 3)) _ => id_level_card m (k : ℕ) (Nat.lt_succ_iff.mp k.isLt)),
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have : (Finset.univ.filter fun k : Fin (m + 3) => (k : ℕ) = m + 1) = {⟨m + 1, by omega⟩} := by
    ext k; simp [Fin.ext_iff]
  rw [this]; simp

end FibMatch


namespace FibMatch
local notation "F" => Nat.fib

/-- Knuth's problem-2 order `2 5 … (3m−1) 3 6 … (3m) 1 4 … (3m−2)`, 0-based. -/
def knuth (m : ℕ) : Equiv.Perm (Fin (3 * m)) where
  toFun i := ⟨if (i : ℕ) < m then 3 * (i : ℕ) + 1 else if (i : ℕ) < 2 * m then 3 * ((i : ℕ) - m) + 2
      else 3 * ((i : ℕ) - 2 * m), by have := i.isLt; split_ifs <;> omega⟩
  invFun v := ⟨if (v : ℕ) % 3 = 1 then (v : ℕ) / 3 else if (v : ℕ) % 3 = 2 then m + (v : ℕ) / 3
      else 2 * m + (v : ℕ) / 3, by have := v.isLt; split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext; have := i.isLt
    simp only
    split_ifs <;> omega
  right_inv v := by
    apply Fin.ext; have := v.isLt
    show (if (if (v : ℕ) % 3 = 1 then (v : ℕ) / 3 else if (v : ℕ) % 3 = 2 then m + (v : ℕ) / 3
      else 2 * m + (v : ℕ) / 3) < m then 3 * (if (v : ℕ) % 3 = 1 then (v : ℕ) / 3 else if (v : ℕ) % 3 = 2 then m + (v : ℕ) / 3
      else 2 * m + (v : ℕ) / 3) + 1 else if (if (v : ℕ) % 3 = 1 then (v : ℕ) / 3 else if (v : ℕ) % 3 = 2 then m + (v : ℕ) / 3
      else 2 * m + (v : ℕ) / 3) < 2 * m then 3 * ((if (v : ℕ) % 3 = 1 then (v : ℕ) / 3 else if (v : ℕ) % 3 = 2 then m + (v : ℕ) / 3
      else 2 * m + (v : ℕ) / 3) - m) + 2 else 3 * ((if (v : ℕ) % 3 = 1 then (v : ℕ) / 3 else if (v : ℕ) % 3 = 2 then m + (v : ℕ) / 3
      else 2 * m + (v : ℕ) / 3) - 2 * m)) = v
    split_ifs <;> omega

lemma knuth_symm (m : ℕ) (v : Fin (3 * m)) : ((knuth m).symm v : ℕ) =
    if (v : ℕ) % 3 = 1 then (v : ℕ) / 3 else if (v : ℕ) % 3 = 2 then m + (v : ℕ) / 3
      else 2 * m + (v : ℕ) / 3 := rfl

/-- the order with `p_{2m+1}` and `p_{2m+2}` exchanged -/
def knuthSw (m : ℕ) (hm : 2 ≤ m) : Equiv.Perm (Fin (3 * m)) :=
  (Equiv.swap (⟨2 * m, by omega⟩ : Fin (3 * m)) (⟨2 * m + 1, by omega⟩ : Fin (3 * m))).trans (knuth m)

lemma knuthSw_symm (m : ℕ) (hm : 2 ≤ m) (v : Fin (3 * m)) : ((knuthSw m hm).symm v : ℕ) =
    if ((knuth m).symm v : ℕ) = 2 * m then 2 * m + 1
    else if ((knuth m).symm v : ℕ) = 2 * m + 1 then 2 * m else (knuth m).symm v := by
  unfold knuthSw
  rw [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_def]
  by_cases h1 : ((knuth m).symm v : ℕ) = 2 * m
  · have : (knuth m).symm v = (⟨2 * m, by omega⟩ : Fin (3 * m)) := Fin.ext h1
    simp [this]
  · by_cases h2 : ((knuth m).symm v : ℕ) = 2 * m + 1
    · have : (knuth m).symm v = (⟨2 * m + 1, by omega⟩ : Fin (3 * m)) := Fin.ext h2
      simp [this]
    · have e1 : (knuth m).symm v ≠ (⟨2 * m, by omega⟩ : Fin (3 * m)) := fun h => h1 (by rw [h])
      have e2 : (knuth m).symm v ≠ (⟨2 * m + 1, by omega⟩ : Fin (3 * m)) := fun h => h2 (by rw [h])
      simp [e1, e2, h1, h2]

lemma lev_sw (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : k ≠ 2 * m + 1) :
    lev (knuthSw m hm) k = lev (knuth m) k := by
  funext v; simp only [lev, knuthSw_symm]
  split_ifs <;> simp_all <;> omega

def wordN (q : ℕ → Bool) (N : ℕ) : List Bool := List.ofFn (fun v : Fin N => q v)

lemma wordN_succ (q : ℕ → Bool) (N : ℕ) : wordN q (N + 1) = wordN q N ++ [q N] := by
  unfold wordN; rw [List.ofFn_succ']; simp

def qK (v : ℕ) : Bool := decide (v % 3 ≠ 0 ∨ v = 0)
def qS (v : ℕ) : Bool := decide (v % 3 ≠ 0 ∨ v = 3)

lemma lev_knuth (m : ℕ) : List.ofFn (lev (knuth m) (2 * m + 1)) = wordN qK (3 * m) := by
  unfold wordN; congr 1; funext v
  simp only [lev, knuth_symm, qK]
  have := v.isLt
  split_ifs <;> rw [decide_eq_decide] <;> omega

lemma lev_knuthSw (m : ℕ) (hm : 2 ≤ m) :
    List.ofFn (lev (knuthSw m hm) (2 * m + 1)) = wordN qS (3 * m) := by
  unfold wordN; congr 1; funext v
  simp only [lev, knuthSw_symm, knuth_symm, qS]
  have := v.isLt
  split_ifs <;> rw [decide_eq_decide] <;> omega

def Vle (v w : V) : Prop := v.a ≤ w.a ∧ v.b ≤ w.b ∧ v.c ≤ w.c ∧ v.d ≤ w.d
instance (v w : V) : Decidable (Vle v w) := by unfold Vle; infer_instance

lemma block (v w : V) (h : Vle v w) (hs : v.a + v.c < w.a + w.c) :
    Vle (step (step (step v false) true) true) (step (step (step w false) true) true) ∧
    (step (step (step v false) true) true).a + (step (step (step v false) true) true).c <
    (step (step (step w false) true) true).a + (step (step (step w false) true) true).c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [step, Vle]; omega

lemma qK_tail (m : ℕ) (hm : 2 ≤ m) : qK (3 * m) = false ∧ qK (3 * m + 1) = true ∧ qK (3 * m + 2) = true := by
  simp only [qK]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
lemma qS_tail (m : ℕ) (hm : 2 ≤ m) : qS (3 * m) = false ∧ qS (3 * m + 1) = true ∧ qS (3 * m + 2) = true := by
  simp only [qS]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega

lemma words_cmp (m : ℕ) (hm : 3 ≤ m) :
    Vle (vec (wordN qK (3 * m))) (vec (wordN qS (3 * m))) ∧
    (vec (wordN qK (3 * m))).a + (vec (wordN qK (3 * m))).c <
      (vec (wordN qS (3 * m))).a + (vec (wordN qS (3 * m))).c := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have e : 3 * (m + 1) = 3 * m + 2 + 1 := by ring
    rw [e, wordN_succ, wordN_succ, wordN_succ, vec_concat, vec_concat, vec_concat,
      wordN_succ, wordN_succ, wordN_succ, vec_concat, vec_concat, vec_concat]
    obtain ⟨a1, a2, a3⟩ := qK_tail m (by omega)
    obtain ⟨b1, b2, b3⟩ := qS_tail m (by omega)
    rw [a1, a2, a3, b1, b2, b3]
    exact block _ _ ih.1 ih.2

lemma treeSize_eq {n} (p : Equiv.Perm (Fin n)) :
    treeSize p = ∑ k : Fin (n + 1), Nw (List.ofFn (lev p k)) := by
  unfold treeSize; exact Finset.sum_congr rfl (fun k _ => level_card p k _)

/-- **Answer to Knuth's second question, m ≥ 3.** Exchanging `p_{2m+1}` and `p_{2m+2}` in Knuth's
problem-2 order gives a strictly larger search tree. -/
theorem knuth_not_max (m : ℕ) (hm : 3 ≤ m) :
    treeSize (knuth m) < treeSize (knuthSw m (by omega)) := by
  rw [treeSize_eq, treeSize_eq]
  apply Finset.sum_lt_sum
  · intro k _
    by_cases hk : (k : ℕ) = 2 * m + 1
    · rw [hk, lev_knuth, lev_knuthSw]; unfold Nw; exact le_of_lt (words_cmp m hm).2
    · rw [lev_sw m (by omega) k hk]
  · refine ⟨(⟨2 * m + 1, by omega⟩ : Fin (3 * m + 1)), Finset.mem_univ _, ?_⟩
    simp only
    rw [lev_knuth, lev_knuthSw]; unfold Nw; exact (words_cmp m hm).2

/-- an order for n = 6 with 90 nodes: 2 5 3 4 1 6 (0-based 1 4 2 3 0 5) -/
def ord6 : Equiv.Perm (Fin 6) where
  toFun := ![1, 4, 2, 3, 0, 5]
  invFun := ![4, 0, 2, 3, 1, 5]
  left_inv := by decide
  right_inv := by decide

/-- **m = 2:** Knuth's order has 86 nodes, `ord6` has 90. -/
theorem knuth_not_max_two : treeSize (knuth 2) = 86 ∧ treeSize ord6 = 90 := by
  rw [treeSize_eq, treeSize_eq]
  decide

end FibMatch


namespace FibMatch
local notation "F" => Nat.fib

/-! ## Uniqueness of the minimisers (n ≥ 5) -/

/-- reflecting all values `v ↦ n-1-v` does not change any level of the tree -/
lemma nodes_rev {n} (p : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    (nodes (p.trans Fin.revPerm) k hk).card = (nodes p k hk).card := by
  refine Finset.card_bij' (fun g _ => fun i => Fin.rev (g i)) (fun g _ => fun i => Fin.rev (g i))
    ?_ ?_ ?_ ?_
  · intro g hg
    simp only [nodes, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    refine ⟨fun i j h => hg.1 (Fin.rev_injective h), fun i => ?_⟩
    have := hg.2 i
    have h1 := (g i).isLt; have h2 := (p (Fin.castLE hk i)).isLt
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev] at *; omega
  · intro g hg
    simp only [nodes, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    refine ⟨fun i j h => hg.1 (by simpa using congrArg Fin.rev h), fun i => ?_⟩
    have := hg.2 i
    have h1 := (g i).isLt; have h2 := (p (Fin.castLE hk i)).isLt
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev] at *; omega
  · intro g _; funext i; simp
  · intro g _; funext i; simp

lemma treeSize_rev {n} (p : Equiv.Perm (Fin n)) : treeSize (p.trans Fin.revPerm) = treeSize p := by
  unfold treeSize; exact Finset.sum_congr rfl (fun k _ => nodes_rev p k _)

/-- at a minimiser every level attains its lower bound -/
lemma level_eq {n} (p : Equiv.Perm (Fin n)) (h : treeSize p = lowerSum n) (k : ℕ) (hk : k ≤ n) :
    Nw (List.ofFn (lev p k)) = lb n k := by
  rw [← level_card p k hk]
  have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun k : Fin (n + 1) => lb n k)
    (g := fun k : Fin (n + 1) => (nodes p k (Nat.lt_succ_iff.mp k.isLt)).card)
    (fun k _ => level_lb p k _)).mp (by unfold treeSize lowerSum at h; exact h.symm)
    ⟨k, by omega⟩ (Finset.mem_univ _)
  exact this.symm

/-! word computations -/

lemma fold_FF (s : V) (j : ℕ) :
    (List.replicate (j + 2) false).foldl step s = ⟨s.a + s.b + s.c + s.d, 0, 0, 0⟩ := by
  induction j with
  | zero => simp [step]; ring
  | succ j ih =>
    rw [List.replicate_succ', List.foldl_append, ih]; simp [step]

lemma vec_app (w₁ w₂ : List Bool) : vec (w₁ ++ w₂) = w₂.foldl step (vec w₁) := by
  simp [vec, List.foldl_append]

lemma vec_F (v : ℕ) : vec (List.replicate (v + 1) false) = ⟨1, 0, 0, 0⟩ := by
  induction v with
  | zero => rfl
  | succ v ih => rw [List.replicate_succ', vec_concat, ih]; rfl

lemma fpos (k : ℕ) : 1 ≤ F (k + 1) := Nat.fib_pos.mpr (by omega)

/-- level 1: a single member strictly inside -/
lemma strict0 (v r : ℕ) :
    2 < Nw (List.replicate (v + 1) false ++ true :: List.replicate (r + 1) false) := by
  have e : List.replicate (v + 1) false ++ true :: List.replicate (r + 1) false =
      (List.replicate (v + 1) false ++ [true]) ++ List.replicate (r + 1) false := by simp
  rw [e]; unfold Nw; rw [(zeros_tail _ r).1, vec_concat, vec_F]; simp [step]

lemma vec_TF1 (i : ℕ) : vec (List.replicate i true ++ [false]) = ⟨F (i + 1), 0, F i + F (i + 1) - 1, 0⟩ := by
  rw [vec_concat, vec_rep]; simp only [step, V.mk.injEq]; have := fpos i
  refine ⟨by omega, trivial, by omega, trivial⟩

lemma vec_TF2 (i j : ℕ) :
    vec (List.replicate i true ++ List.replicate (j + 2) false) = ⟨F (i + 3) - 1, 0, 0, 0⟩ := by
  rw [vec_app, vec_rep, fold_FF]
  have := fib3 i; have := Nat.fib_add_two (n := i); have := fpos i
  simp only [V.mk.injEq]
  exact ⟨by omega, trivial, trivial, trivial⟩

/-- levels `k = i+1 ≥ 2`: first `i` in place, then one member `v > i` -/
lemma strict1 (i j r : ℕ) (hi : 1 ≤ i) (hz : 2 ≤ j + 1 + r) (hex : ¬(i = 1 ∧ r = 0)) :
    F (i + 4) - 1 < Nw (List.replicate i true ++ List.replicate (j + 1) false ++ true :: List.replicate r false) := by
  have e4 : F (i + 4) = F (i + 3) + F (i + 2) := fib3 (i + 1)
  have e3 : F (i + 3) = F (i + 2) + F (i + 1) := fib3 i
  have e2 : F (i + 2) = F i + F (i + 1) := Nat.fib_add_two
  have f1 := fpos i
  have f2 : 2 ≤ F (i + 2) := by
    have : F 3 ≤ F (i + 2) := Nat.fib_mono (by omega)
    have h3 : F 3 = 2 := rfl
    omega
  rcases j with _ | j
  · -- one gap
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have e : List.replicate i true ++ List.replicate (0 + 1) false ++ true :: List.replicate (r + 1) false =
        ((List.replicate i true ++ [false]) ++ [true]) ++ List.replicate (r + 1) false := by simp
    rw [e]; unfold Nw; rw [(zeros_tail _ r).1, vec_concat, vec_TF1]
    simp only [step]; omega
  · rcases r with _ | r
    · have hi2 : 2 ≤ i := by omega
      have f3 : 2 ≤ F (i + 1) := by
        have : F 3 ≤ F (i + 1) := Nat.fib_mono (by omega)
        have h3 : F 3 = 2 := rfl
        omega
      have e : List.replicate i true ++ List.replicate (j + 1 + 1) false ++ true :: List.replicate 0 false =
          (List.replicate i true ++ List.replicate (j + 2) false) ++ [true] := by simp
      rw [e]; unfold Nw; rw [vec_concat, vec_TF2]
      simp only [step]; omega
    · have e : List.replicate i true ++ List.replicate (j + 1 + 1) false ++ true :: List.replicate (r + 1) false =
          ((List.replicate i true ++ List.replicate (j + 2) false) ++ [true]) ++ List.replicate (r + 1) false := by
        simp
      rw [e]; unfold Nw; rw [(zeros_tail _ r).1, vec_concat, vec_TF2]
      simp only [step]; omega

/-- level 3 when `p₁ = 1`, `p₂ = n` (0-based `0`, `n-1`) -/
lemma strict3 (a b : ℕ) (h : 2 ≤ a + b) :
    7 < Nw ([true] ++ List.replicate a false ++ true :: List.replicate b false ++ [true]) := by
  rcases a with _ | _ | a
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    rw [show [true] ++ List.replicate 0 false ++ true :: List.replicate (b + 2) false ++ [true] =
      ([true, true] ++ List.replicate (b + 2) false) ++ [true] by simp]
    unfold Nw; rw [vec_concat, vec_app, fold_FF]; simp [vec, step]
  · rcases b with _ | _ | b
    · omega
    · rw [show [true] ++ List.replicate (0 + 1) false ++ true :: List.replicate (0 + 1) false ++ [true] =
        [true, false, true, false, true] by simp]
      decide
    · rw [show [true] ++ List.replicate (0 + 1) false ++ true :: List.replicate (b + 2) false ++ [true] =
        ([true, false, true] ++ List.replicate (b + 2) false) ++ [true] by simp]
      unfold Nw; rw [vec_concat, vec_app, fold_FF]; simp [vec, step]
  · rcases b with _ | _ | b
    · rw [show [true] ++ List.replicate (a + 2) false ++ true :: List.replicate 0 false ++ [true] =
        (([true] ++ List.replicate (a + 2) false) ++ [true]) ++ [true] by simp]
      unfold Nw; rw [vec_concat, vec_concat, vec_app, fold_FF]; simp [vec, step]
    · rw [show [true] ++ List.replicate (a + 2) false ++ true :: List.replicate (0 + 1) false ++ [true] =
        ((([true] ++ List.replicate (a + 2) false) ++ [true]) ++ [false]) ++ [true] by simp]
      unfold Nw; rw [vec_concat, vec_concat, vec_concat, vec_app, fold_FF]; simp [vec, step]
    · rw [show [true] ++ List.replicate (a + 2) false ++ true :: List.replicate (b + 2) false ++ [true] =
        ((([true] ++ List.replicate (a + 2) false) ++ [true]) ++ List.replicate (b + 2) false) ++ [true] by simp]
      unfold Nw; rw [vec_concat, vec_app, fold_FF, vec_concat, vec_app, fold_FF]; simp [vec, step]


lemma word_shape1 (N i v : ℕ) (hiv : i ≤ v) (hv : v < N) :
    List.ofFn (fun u : Fin N => decide ((u : ℕ) < i ∨ (u : ℕ) = v)) =
      List.replicate i true ++ List.replicate (v - i) false ++ true :: List.replicate (N - 1 - v) false := by
  apply List.ext_getElem
  · simp; omega
  · intro t h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_replicate, List.length_append,
      List.getElem_replicate, List.getElem_cons]
    split_ifs <;> simp_all <;> omega

lemma word_shape3 (N w : ℕ) (h0 : 0 < w) (hw : w + 1 < N) :
    List.ofFn (fun u : Fin N => decide ((u : ℕ) = 0 ∨ (u : ℕ) = w ∨ (u : ℕ) = N - 1)) =
      [true] ++ List.replicate (w - 1) false ++ true :: List.replicate (N - 2 - w) false ++ [true] := by
  apply List.ext_getElem
  · simp; omega
  · intro t h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_replicate, List.length_append,
      List.getElem_replicate, List.getElem_cons, List.length_cons, List.length_ofFn, List.length_nil]
    split_ifs <;> simp_all <;> omega

lemma lb_low (n k : ℕ) (h : k + 2 ≤ n) : lb n k = F (k + 3) - 1 := by
  unfold lb; rw [if_pos h]

/-- the core of uniqueness: a minimiser starting with `1` is `1 2 … (n-2) n (n-1)` -/
lemma min_unique_core (m : ℕ) (hm : 3 ≤ m) (p : Equiv.Perm (Fin (m + 2)))
    (h : treeSize p = lowerSum (m + 2)) (h0 : (p ⟨0, by omega⟩ : ℕ) = 0) : p = pstar m := by
  have hval : ∀ (x : Fin (m + 2)) (j : ℕ) (hj : j < m + 2), (p ⟨j, hj⟩ : ℕ) = x → (p.symm x : ℕ) = j := by
    intro x j hj hx
    have : p ⟨j, hj⟩ = x := Fin.ext hx
    rw [← this]; simp
  -- p₂ ≠ n
  have h1 : (p ⟨1, by omega⟩ : ℕ) ≠ m + 1 := by
    intro h1
    set w := (p ⟨2, by omega⟩ : ℕ) with hw
    have hw0 : w ≠ 0 := by
      intro e; have := p.injective (Fin.ext (h0.trans e.symm) : p ⟨0, by omega⟩ = p ⟨2, by omega⟩)
      simp [Fin.ext_iff] at this
    have hw1 : w ≠ m + 1 := by
      intro e; have := p.injective (Fin.ext (h1.trans e.symm) : p ⟨1, by omega⟩ = p ⟨2, by omega⟩)
      simp [Fin.ext_iff] at this
    have hwl : w < m + 2 := (p ⟨2, by omega⟩).isLt
    have hl : lev p 3 = fun u : Fin (m + 2) => decide ((u : ℕ) = 0 ∨ (u : ℕ) = w ∨ (u : ℕ) = m + 2 - 1) := by
      funext u; simp only [lev, decide_eq_decide]
      constructor
      · intro hu
        have e : p (p.symm u) = u := by simp
        interval_cases hj : (p.symm u : ℕ)
        · left; rw [← e, show p.symm u = ⟨0, by omega⟩ from Fin.ext hj]; exact h0
        · right; right; rw [← e, show p.symm u = ⟨1, by omega⟩ from Fin.ext hj]; omega
        · right; left; rw [← e, show p.symm u = ⟨2, by omega⟩ from Fin.ext hj]
      · rintro (hu | hu | hu)
        · rw [hval u 0 (by omega) (h0.trans hu.symm)]; omega
        · rw [hval u 2 (by omega) hu.symm]; omega
        · rw [hval u 1 (by omega) (by omega)]; omega
    have hN := level_eq p h 3 (by omega)
    rw [hl, word_shape3 _ _ (by omega) (by omega), lb_low _ _ (by omega)] at hN
    have := strict3 (w - 1) (m + 2 - 2 - w) (by omega)
    have e6 : F (3 + 3) = 8 := rfl
    omega
  -- p_{i+1} = i+1 for i < n-2
  have hfix : ∀ i (hi : i < m), (p ⟨i, by omega⟩ : ℕ) = i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact h0
      set v := (p ⟨i, by omega⟩ : ℕ) with hv
      have hvl : v < m + 2 := (p ⟨i, by omega⟩).isLt
      have hvi : i ≤ v := by
        by_contra hc
        have e := ih v (by omega) (by omega)
        have := p.injective (Fin.ext (e.trans hv) : p ⟨v, by omega⟩ = p ⟨i, by omega⟩)
        simp [Fin.ext_iff] at this; omega
      by_contra hne
      have hl : lev p (i + 1) = fun u : Fin (m + 2) => decide ((u : ℕ) < i ∨ (u : ℕ) = v) := by
        funext u; simp only [lev, decide_eq_decide]
        constructor
        · intro hu
          have e : p (p.symm u) = u := by simp
          by_cases hj : (p.symm u : ℕ) < i
          · left
            have := ih _ hj (by omega)
            rw [← e, show p.symm u = ⟨(p.symm u : ℕ), by omega⟩ from Fin.ext rfl]; omega
          · right
            rw [← e, show p.symm u = ⟨i, by omega⟩ from Fin.ext (by first | omega | (simp; omega))]
        · rintro (hu | hu)
          · rw [hval u u (by omega) (ih _ hu (by omega))]; omega
          · rw [hval u i (by omega) hu.symm]; omega
      have hN := level_eq p h (i + 1) (by omega)
      rw [hl, word_shape1 _ _ _ hvi hvl, lb_low _ _ (by omega)] at hN
      obtain ⟨j, hj⟩ : ∃ j, v - i = j + 1 := ⟨v - i - 1, by omega⟩
      rw [hj] at hN
      have := strict1 i j (m + 2 - 1 - v) hipos (by omega) (by
        rintro ⟨rfl, hr⟩; exact h1 (by omega))
      have e : i + 1 + 3 = i + 4 := rfl
      rw [e] at hN; omega
  -- the last two places
  have hlast : ∀ x : Fin (m + 2), m ≤ (x : ℕ) → m ≤ (p x : ℕ) := by
    intro x hx
    by_contra hc
    have e := hfix (p x) (by omega)
    have := p.injective (Fin.ext e : p ⟨(p x : ℕ), by omega⟩ = p x)
    simp [Fin.ext_iff] at this; omega
  have hA := hlast ⟨m, by omega⟩ (le_refl _)
  have hB := hlast ⟨m + 1, by omega⟩ (by simp)
  have hAB : (p ⟨m, by omega⟩ : ℕ) ≠ p ⟨m + 1, by omega⟩ := by
    intro e; have := p.injective (Fin.ext e); simp [Fin.ext_iff] at this
  have hAl := (p ⟨m, by omega⟩).isLt
  have hBl := (p ⟨m + 1, by omega⟩).isLt
  by_cases hc : (p ⟨m, by omega⟩ : ℕ) = m
  · -- then p is the identity, which is not minimal
    exfalso
    have hid : p = Equiv.refl _ := by
      ext x
      simp only [Equiv.refl_apply]
      by_cases hx : (x : ℕ) < m
      · exact hfix x hx
      · by_cases hx2 : (x : ℕ) = m
        · rw [show x = ⟨m, by omega⟩ from Fin.ext hx2]; exact hc
        · rw [show x = ⟨m + 1, by omega⟩ from Fin.ext (by first | omega | (simp; omega))]; simp; omega
    have := treeSize_id m
    rw [← hid, h, ← treeSize_pstar] at this
    have : 1 ≤ F m := Nat.fib_pos.mpr (by omega)
    omega
  · ext x
    have hs : (pstar m x : ℕ) = if (x : ℕ) = m then m + 1 else if (x : ℕ) = m + 1 then m else x := by
      rw [← pstar_val]; unfold pstar; rw [Equiv.symm_swap]
    rw [hs]
    by_cases hx : (x : ℕ) < m
    · rw [hfix x hx]; split_ifs <;> omega
    · by_cases hx2 : (x : ℕ) = m
      · rw [show x = ⟨m, by omega⟩ from Fin.ext hx2]; simp; omega
      · rw [show x = ⟨m + 1, by omega⟩ from Fin.ext (by first | omega | (simp; omega))]; simp; omega

/-- **Uniqueness of the minimisers.** For `n = m + 2 ≥ 5`, the only orders with the minimum number
of nodes are `1 2 … (n-2) n (n-1)` and its mirror image `n (n-1) … 3 1 2`. -/
theorem min_unique (m : ℕ) (hm : 3 ≤ m) (p : Equiv.Perm (Fin (m + 2))) :
    treeSize p = treeSize (pstar m) ↔ p = pstar m ∨ p = (pstar m).trans Fin.revPerm := by
  constructor
  · intro h
    rw [treeSize_pstar] at h
    -- the first element is an end point
    have hend : (p ⟨0, by omega⟩ : ℕ) = 0 ∨ (p ⟨0, by omega⟩ : ℕ) = m + 1 := by
      set v := (p ⟨0, by omega⟩ : ℕ) with hv
      have hvl : v < m + 2 := (p ⟨0, by omega⟩).isLt
      by_contra hc
      have hl : lev p 1 = fun u : Fin (m + 2) => decide ((u : ℕ) < 0 ∨ (u : ℕ) = v) := by
        funext u; simp only [lev, decide_eq_decide]
        constructor
        · intro hu
          have e : p (p.symm u) = u := by simp
          right; rw [← e, show p.symm u = ⟨0, by omega⟩ from Fin.ext (show (p.symm u : ℕ) = 0 by omega)]
        · rintro (hu | hu)
          · omega
          · have : p ⟨0, by omega⟩ = u := Fin.ext hu.symm
            rw [← this]; simp
      have hN := level_eq p h 1 (by omega)
      rw [hl, word_shape1 _ _ _ (by omega) hvl, lb_low _ _ (by omega)] at hN
      obtain ⟨v', hv'⟩ : ∃ v', v - 0 = v' + 1 := ⟨v - 1, by omega⟩
      obtain ⟨r, hr⟩ : ∃ r, m + 2 - 1 - v = r + 1 := ⟨m - v, by omega⟩
      rw [hv', hr] at hN
      have := strict0 v' r
      have e4 : F (1 + 3) = 3 := rfl
      simp only [List.replicate_zero, List.nil_append] at hN
      omega
    rcases hend with h0 | h0
    · left; exact min_unique_core m hm p h h0
    · right
      have hq := min_unique_core m hm (p.trans Fin.revPerm) (by rw [treeSize_rev]; exact h)
        (by simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]; omega)
      rw [← hq]; ext x; simp
  · rintro (rfl | rfl)
    · rfl
    · exact treeSize_rev _

end FibMatch


namespace FibMatch
local notation "F" => Nat.fib

/-! ## Theorem 3: Knuth's problem-2 order is exponentially far from the maximum -/

/-- weight used for the upper bound on Knuth's order -/
def lin (s : V) : ℕ := 20 * s.a + 11 * s.b + 20 * s.c + 11 * s.d

def blk3 (s : V) (x y z : Bool) : V := step (step (step s x) y) z

lemma blk_ub (s : V) (x y z : Bool) (hx : x = false) (hzy : z = true → y = true) :
    20 * lin (blk3 s x y z) ≤ 113 * lin s := by
  subst hx
  cases y <;> cases z <;> simp_all [blk3, step, lin] <;> omega

lemma fib_le5 (n : ℕ) (hn : 1 ≤ n) : F (n + 3) ≤ 5 * F n := by
  have e3 : F (n + 3) = F (n + 2) + F (n + 1) := fib3 n
  have e2 : F (n + 2) = F n + F (n + 1) := Nat.fib_add_two
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e1 : F (k + 1 + 1) = F k + F (k + 1) := Nat.fib_add_two
  have : F k ≤ F (k + 1) := Nat.fib_le_fib_succ
  omega

lemma fib_3j (j : ℕ) : F (3 * j + 1) ≤ 5 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 3 * (j + 1) + 1 = (3 * j + 1) + 3 by ring, pow_succ]
    have := fib_le5 (3 * j + 1) (by omega)
    omega

lemma lin_T (j : ℕ) : 20 ^ j * lin (vec (List.replicate (3 * j) true)) ≤ 62 * 113 ^ j := by
  rw [vec_rep]; simp only [lin]
  have h1 : F (3 * j) ≤ F (3 * j + 1) := Nat.fib_le_fib_succ
  have h2 := fib_3j j
  have h3 : 20 ^ j * 5 ^ j ≤ 113 ^ j := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) j
  have h4 : 20 * 0 + 11 * F (3 * j) + 20 * F (3 * j + 1) + 11 * (F (3 * j + 1) - 1) ≤ 62 * 5 ^ j := by
    omega
  calc 20 ^ j * (20 * 0 + 11 * F (3 * j) + 20 * F (3 * j + 1) + 11 * (F (3 * j + 1) - 1))
      ≤ 20 ^ j * (62 * 5 ^ j) := Nat.mul_le_mul_left _ h4
    _ = 62 * (20 ^ j * 5 ^ j) := by ring
    _ ≤ 62 * 113 ^ j := Nat.mul_le_mul_left _ h3

lemma wordN_allT (q : ℕ → Bool) (N : ℕ) (h : ∀ v < N, q v = true) :
    wordN q N = List.replicate N true := by
  apply List.ext_getElem
  · simp [wordN]
  · intro i h1 h2
    simp only [wordN, List.getElem_ofFn, List.getElem_replicate]
    exact h i (by simpa [wordN] using h1)

lemma wordN_blk (q : ℕ → Bool) (j : ℕ) :
    vec (wordN q (3 * (j + 1))) = blk3 (vec (wordN q (3 * j))) (q (3 * j)) (q (3 * j + 1)) (q (3 * j + 2)) := by
  rw [show 3 * (j + 1) = 3 * j + 2 + 1 by ring, wordN_succ, wordN_succ, wordN_succ]
  simp only [vec_concat, blk3]

/-- words made of blocks `TTT…TTT` followed by blocks from `FTT, FTF, FFF` -/
lemma ub_words (q : ℕ → Bool)
    (hA : ∀ i, q (3 * i) = true → q (3 * i + 1) = true ∧ q (3 * i + 2) = true)
    (hB : ∀ i, q (3 * i + 2) = true → q (3 * i + 1) = true)
    (hC : ∀ i i', i' ≤ i → q (3 * i) = true → q (3 * i') = true) (j : ℕ) :
    20 ^ j * lin (vec (wordN q (3 * j))) ≤ 62 * 113 ^ j := by
  induction j with
  | zero => simp [wordN, vec, lin]
  | succ j ih =>
    by_cases hq : q (3 * j) = true
    · rw [wordN_allT q _ (fun v hv => by
        have hi := hC j (v / 3) (by omega) hq
        have := hA (v / 3) hi
        have hv3 : v = 3 * (v / 3) + v % 3 := (Nat.div_add_mod v 3).symm
        rcases (by omega : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2) with h | h | h
        · rw [show v = 3 * (v / 3) by omega]; exact hi
        · rw [show v = 3 * (v / 3) + 1 by omega]; exact this.1
        · rw [show v = 3 * (v / 3) + 2 by omega]; exact this.2)]
      exact lin_T (j + 1)
    · rw [wordN_blk]
      have hb := blk_ub (vec (wordN q (3 * j))) (q (3 * j)) (q (3 * j + 1)) (q (3 * j + 2))
        (by simpa using hq) (hB j)
      calc 20 ^ (j + 1) * lin (blk3 _ _ _ _)
          = 20 ^ j * (20 * lin (blk3 (vec (wordN q (3 * j))) (q (3 * j)) (q (3 * j + 1)) (q (3 * j + 2)))) := by
            ring
        _ ≤ 20 ^ j * (113 * lin (vec (wordN q (3 * j)))) := Nat.mul_le_mul_left _ hb
        _ = 113 * (20 ^ j * lin (vec (wordN q (3 * j)))) := by ring
        _ ≤ 113 * (62 * 113 ^ j) := Nat.mul_le_mul_left _ ih
        _ = 62 * 113 ^ (j + 1) := by ring

def qk (m k : ℕ) (v : ℕ) : Bool :=
  decide ((if v % 3 = 1 then v / 3 else if v % 3 = 2 then m + v / 3 else 2 * m + v / 3) < k)

lemma lev_knuth_k (m k : ℕ) : List.ofFn (lev (knuth m) k) = wordN (qk m k) (3 * m) := by
  unfold wordN; congr 1

lemma knuth_level_ub (m k : ℕ) : 20 ^ (m + 1) * Nw (List.ofFn (lev (knuth m) k)) ≤ 62 * 113 ^ m := by
  rw [lev_knuth_k]
  have h := ub_words (qk m k)
    (fun i hi => by simp only [qk, decide_eq_true_eq] at hi ⊢; split_ifs at hi ⊢ <;> omega)
    (fun i hi => by simp only [qk, decide_eq_true_eq] at hi ⊢; split_ifs at hi ⊢ <;> omega)
    (fun i i' hii hi => by simp only [qk, decide_eq_true_eq] at hi ⊢; split_ifs at hi ⊢ <;> omega) m
  have : 20 * Nw (wordN (qk m k) (3 * m)) ≤ lin (vec (wordN (qk m k) (3 * m))) := by
    unfold Nw lin; omega
  calc 20 ^ (m + 1) * Nw (wordN (qk m k) (3 * m)) = 20 ^ m * (20 * Nw (wordN (qk m k) (3 * m))) := by ring
    _ ≤ 20 ^ m * lin (vec (wordN (qk m k) (3 * m))) := Nat.mul_le_mul_left _ this
    _ ≤ 62 * 113 ^ m := h

/-- upper bound for Knuth's order -/
theorem knuth_ub (m : ℕ) : 20 ^ (m + 1) * treeSize (knuth m) ≤ (3 * m + 1) * (62 * 113 ^ m) := by
  rw [treeSize_eq, Finset.mul_sum]
  calc ∑ k : Fin (3 * m + 1), 20 ^ (m + 1) * Nw (List.ofFn (lev (knuth m) k))
      ≤ ∑ _k : Fin (3 * m + 1), 62 * 113 ^ m := Finset.sum_le_sum (fun k _ => knuth_level_ub m k)
    _ = (3 * m + 1) * (62 * 113 ^ m) := by simp


/-- the order: first all numbers `≤ 12t` that are not `≡ 0 mod 4` (1-based), in increasing order,
then the multiples of 4 up to `12t`, then the rest; `t = ⌊m/4⌋`, `n = 3m` -/
def sk (m : ℕ) : Equiv.Perm (Fin (3 * m)) where
  toFun i := ⟨if (i : ℕ) < 9 * (m / 4) then 4 * ((i : ℕ) / 3) + (i : ℕ) % 3
      else if (i : ℕ) < 12 * (m / 4) then 4 * ((i : ℕ) - 9 * (m / 4)) + 3 else i,
    by have := i.isLt; split_ifs <;> omega⟩
  invFun v := ⟨if (v : ℕ) < 12 * (m / 4) then
      (if (v : ℕ) % 4 = 3 then 9 * (m / 4) + (v : ℕ) / 4 else 3 * ((v : ℕ) / 4) + (v : ℕ) % 4) else v,
    by have := v.isLt; split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext; have := i.isLt
    dsimp only
    split_ifs <;> omega
  right_inv v := by
    apply Fin.ext; have := v.isLt
    dsimp only
    split_ifs <;> omega

lemma sk_symm (m : ℕ) (v : Fin (3 * m)) : ((sk m).symm v : ℕ) = if (v : ℕ) < 12 * (m / 4) then
      (if (v : ℕ) % 4 = 3 then 9 * (m / 4) + (v : ℕ) / 4 else 3 * ((v : ℕ) / 4) + (v : ℕ) % 4) else v := rfl

def qs (m : ℕ) (v : ℕ) : Bool := decide (v < 12 * (m / 4) ∧ v % 4 ≠ 3)

lemma lev_sk (m : ℕ) : List.ofFn (lev (sk m) (9 * (m / 4))) = wordN (qs m) (3 * m) := by
  unfold wordN; congr 1; funext v
  simp only [lev, sk_symm, qs]
  split_ifs <;> rw [decide_eq_decide] <;> omega

lemma wordN_tailF (q : ℕ → Bool) (N r : ℕ) (h : ∀ v, N ≤ v → v < N + r → q v = false) :
    wordN q (N + r) = wordN q N ++ List.replicate r false := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, wordN_succ, ih (fun v h1 h2 => h v h1 (by omega)), h (N + r) (by omega) (by omega),
      List.replicate_succ', List.append_assoc]

lemma Nw_tailF (w : List Bool) (r : ℕ) : Nw w ≤ Nw (w ++ List.replicate r false) := by
  rcases r with _ | r
  · simp
  · have := (zeros_tail w r).1
    unfold Nw; rw [this]; omega

lemma blk4 (s : V) : step (step (step (step s true) true) true) false =
    ⟨7 * s.a + 2 * s.b + 3 * s.c, 0, 7 * s.a + 3 * s.b + 4 * s.c + s.d, 0⟩ := by
  simp only [step, V.mk.injEq]; refine ⟨by ring, trivial, by ring, trivial⟩

lemma lb_words (q : ℕ → Bool) (J : ℕ)
    (hq : ∀ i < J, q (4 * i) = true ∧ q (4 * i + 1) = true ∧ q (4 * i + 2) = true ∧ q (4 * i + 3) = false)
    (j : ℕ) (hj : j < J) :
    9 * 103 ^ j ≤ 3 * 10 ^ j * (vec (wordN q (4 * (j + 1)))).a ∧
    10 * 103 ^ j ≤ 3 * 10 ^ j * (vec (wordN q (4 * (j + 1)))).c := by
  have dec : ∀ i, vec (wordN q (4 * (i + 1))) = step (step (step (step (vec (wordN q (4 * i)))
      (q (4 * i))) (q (4 * i + 1))) (q (4 * i + 2))) (q (4 * i + 3)) := by
    intro i
    rw [show 4 * (i + 1) = 4 * i + 3 + 1 by ring, wordN_succ, wordN_succ, wordN_succ, wordN_succ]
    simp only [vec_concat]
  induction j with
  | zero =>
    obtain ⟨h1, h2, h3, h4⟩ := hq 0 hj
    rw [dec]; simp only [Nat.mul_zero, Nat.zero_add] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]; simp [wordN, vec, step]
  | succ j ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := hq (j + 1) hj
    rw [dec, h1, h2, h3, h4, blk4]
    set s := vec (wordN q (4 * (j + 1)))
    simp only
    set P := 103 ^ j
    set X := 3 * 10 ^ j * s.a
    set Y := 3 * 10 ^ j * s.c
    have ea : 3 * 10 ^ (j + 1) * (7 * s.a + 2 * s.b + 3 * s.c) = 10 * (7 * X + 3 * Y) + 60 * 10 ^ j * s.b := by
      simp only [X, Y]; ring
    have ec : 3 * 10 ^ (j + 1) * (7 * s.a + 3 * s.b + 4 * s.c + s.d) =
        10 * (7 * X + 4 * Y) + 30 * 10 ^ j * (3 * s.b + s.d) := by
      simp only [X, Y]; ring
    have ep : 103 ^ (j + 1) = 103 * P := by simp only [P]; ring
    rw [ea, ec, ep]
    constructor <;> omega

/-- lower bound for the order `sk` -/
theorem sk_lb (t : ℕ) (m : ℕ) (ht : m / 4 = t + 1) :
    19 * 103 ^ (3 * t + 2) ≤ 3 * 10 ^ (3 * t + 2) * treeSize (sk m) := by
  have hlev : Nw (List.ofFn (lev (sk m) (9 * (m / 4)))) ≤ treeSize (sk m) := by
    rw [treeSize_eq]
    exact Finset.single_le_sum (f := fun k : Fin (3 * m + 1) => Nw (List.ofFn (lev (sk m) k)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨9 * (m / 4), by omega⟩)
  have ew : wordN (qs m) (3 * m) = wordN (qs m) (12 * (m / 4)) ++ List.replicate (3 * m - 12 * (m / 4)) false := by
    conv_lhs => rw [show 3 * m = 12 * (m / 4) + (3 * m - 12 * (m / 4)) by omega]
    exact wordN_tailF _ _ _ (fun v h1 h2 => by simp only [qs, decide_eq_false_iff_not]; omega)
  rw [lev_sk, ew] at hlev
  have hb := lb_words (qs m) (3 * (m / 4)) (fun i hi => by
    simp only [qs, decide_eq_true_eq, decide_eq_false_iff_not]; omega) (3 * t + 2) (by omega)
  rw [show 4 * (3 * t + 2 + 1) = 12 * (m / 4) by omega] at hb
  have hm := Nw_tailF (wordN (qs m) (12 * (m / 4))) (3 * m - 12 * (m / 4))
  have hn : (vec (wordN (qs m) (12 * (m / 4)))).a + (vec (wordN (qs m) (12 * (m / 4)))).c =
      Nw (wordN (qs m) (12 * (m / 4))) := rfl
  have : 3 * 10 ^ (3 * t + 2) * Nw (wordN (qs m) (12 * (m / 4))) ≤ 3 * 10 ^ (3 * t + 2) * treeSize (sk m) :=
    Nat.mul_le_mul_left _ (hm.trans hlev)
  rw [← hn, Nat.mul_add] at this
  omega


/-- exponential beats linear: with `B = 113⁴·1000 < A = 20⁴·103³` -/
lemma exp_beats (K : ℕ) : ∃ t0, ∀ t ≥ t0, K * (12 * t + 22) * (113 ^ 4 * 1000) ^ t ≤ (20 ^ 4 * 103 ^ 3) ^ t := by
  set A : ℕ := 20 ^ 4 * 103 ^ 3
  set B : ℕ := 113 ^ 4 * 1000
  have hB : (0 : ℝ) < B := by simp only [B]; norm_num
  have hr : (1 : ℝ) < (A : ℝ) / B := by
    rw [lt_div_iff₀ hB]; simp only [A, B]; norm_num
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have hpos : (0 : ℝ) < 1 / (34 * K + 1) := by positivity
  obtain ⟨t0, ht0⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hpos))
  refine ⟨max t0 1, fun t ht => ?_⟩
  have h1 := ht0 t (le_of_max_le_left ht)
  have ht1 : 1 ≤ t := le_of_max_le_right ht
  simp only [pow_one, div_pow] at h1
  have hAt : (0 : ℝ) < (A : ℝ) ^ t := by positivity
  have hBt : (0 : ℝ) < (B : ℝ) ^ t := by positivity
  rw [div_div_eq_mul_div, div_lt_div_iff₀ hAt (by positivity)] at h1
  -- h1 : t * B^t * (34K+1) < 1 * A^t
  have h2 : ((34 * K + 1) * t * B ^ t : ℕ) ≤ A ^ t := by
    have : ((34 * K + 1) * t * B ^ t : ℝ) ≤ (A : ℝ) ^ t := by nlinarith
    exact_mod_cast this
  have h3 : K * (12 * t + 22) ≤ (34 * K + 1) * t := by nlinarith
  calc K * (12 * t + 22) * B ^ t ≤ (34 * K + 1) * t * B ^ t := Nat.mul_le_mul_right _ h3
    _ ≤ A ^ t := h2

/-- **Theorem 3.** The ratio between the largest search tree and the tree of Knuth's problem-2 order
tends to infinity: for every `C`, once `m` is large enough, the order `sk m` has more than `C` times as
many nodes as Knuth's order on `n = 3m` elements. -/
theorem knuth_far (C : ℕ) : ∃ m0, ∀ m ≥ m0, C * treeSize (knuth m) ≤ treeSize (sk m) := by
  obtain ⟨t0, ht0⟩ := exp_beats (C * 3 * 100 * 62 * 113 ^ 7)
  refine ⟨4 * t0 + 4, fun m hm => ?_⟩
  set t := m / 4 - 1 with htdef
  have ht : m / 4 = t + 1 := by omega
  have htt : t0 ≤ t := by omega
  have hub := knuth_ub m
  have hlb := sk_lb t m ht
  have key := ht0 t htt
  have p1 : 113 ^ m ≤ (113 ^ 4) ^ t * 113 ^ 7 := by
    rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have p2 : (20 ^ 4) ^ t ≤ 20 ^ (m + 1) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have p3 : (103 ^ 3) ^ t ≤ 103 ^ (3 * t + 2) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have p4 : 10 ^ (3 * t + 2) = 100 * 1000 ^ t := by
    rw [pow_add, pow_mul]; norm_num; ring
  have hm3 : 3 * m + 1 ≤ 12 * t + 22 := by omega
  have hD : 0 < 20 ^ (m + 1) * (3 * 10 ^ (3 * t + 2)) := by positivity
  apply Nat.le_of_mul_le_mul_right _ hD
  calc C * treeSize (knuth m) * (20 ^ (m + 1) * (3 * 10 ^ (3 * t + 2)))
      = (C * 3 * 10 ^ (3 * t + 2)) * (20 ^ (m + 1) * treeSize (knuth m)) := by ring
    _ ≤ (C * 3 * 10 ^ (3 * t + 2)) * ((3 * m + 1) * (62 * 113 ^ m)) := by gcongr
    _ ≤ (C * 3 * (100 * 1000 ^ t)) * ((12 * t + 22) * (62 * ((113 ^ 4) ^ t * 113 ^ 7))) := by
        rw [p4]; gcongr
    _ = C * 3 * 100 * 62 * 113 ^ 7 * (12 * t + 22) * (113 ^ 4 * 1000) ^ t := by rw [mul_pow]; ring
    _ ≤ (20 ^ 4 * 103 ^ 3) ^ t := key
    _ = (20 ^ 4) ^ t * (103 ^ 3) ^ t := by rw [mul_pow]
    _ ≤ 20 ^ (m + 1) * 103 ^ (3 * t + 2) := Nat.mul_le_mul p2 p3
    _ ≤ 20 ^ (m + 1) * (19 * 103 ^ (3 * t + 2)) := by gcongr; omega
    _ ≤ 20 ^ (m + 1) * (3 * 10 ^ (3 * t + 2) * treeSize (sk m)) := by gcongr
    _ = treeSize (sk m) * (20 ^ (m + 1) * (3 * 10 ^ (3 * t + 2))) := by ring

end FibMatch

namespace FibMatch

/-- Corollary: `max_p T(p) / T(Knuth's order) → ∞`. -/
theorem knuth_ratio_unbounded (C : ℕ) :
    ∃ m0, ∀ m ≥ m0, ∃ p : Equiv.Perm (Fin (3 * m)), C * treeSize (knuth m) ≤ treeSize p := by
  obtain ⟨m0, h⟩ := knuth_far C
  exact ⟨m0, fun m hm => ⟨sk m, h m hm⟩⟩

end FibMatch


namespace FibMatch

/-! ## The exact gain of the swap in Theorem 2 -/

/-- `(U k, V k)`: `U = 1, 6, 34, 192, …` is Knuth's sequence -/
def UV : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => (4 * (UV k).1 + 2 * (UV k).2, 3 * (UV k).1 + 2 * (UV k).2)

def U (k : ℕ) : ℕ := (UV k).1

lemma U_rec (k : ℕ) : U (k + 2) + 2 * U k = 6 * U (k + 1) := by
  simp only [U, UV]; ring

example : U 0 = 1 ∧ U 1 = 6 ∧ U 2 = 34 ∧ U 3 = 192 := by decide

lemma ftt (s : V) :
    (step (step (step s false) true) true).a + (step (step (step s false) true) true).c =
      4 * (s.a + s.c) + 2 * (s.b + s.d) ∧
    (step (step (step s false) true) true).b + (step (step (step s false) true) true).d =
      3 * (s.a + s.c) + 2 * (s.b + s.d) := by
  simp only [step]; constructor <;> ring

lemma words_gain (m : ℕ) (hm : 3 ≤ m) :
    (vec (wordN qS (3 * m))).a + (vec (wordN qS (3 * m))).c =
      (vec (wordN qK (3 * m))).a + (vec (wordN qK (3 * m))).c + 18 * (UV (m - 3)).1 ∧
    (vec (wordN qS (3 * m))).b + (vec (wordN qS (3 * m))).d =
      (vec (wordN qK (3 * m))).b + (vec (wordN qK (3 * m))).d + 18 * (UV (m - 3)).2 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have e : 3 * (m + 1) = 3 * m + 2 + 1 := by ring
    rw [e, wordN_succ, wordN_succ, wordN_succ, vec_concat, vec_concat, vec_concat,
      wordN_succ, wordN_succ, wordN_succ, vec_concat, vec_concat, vec_concat]
    obtain ⟨a1, a2, a3⟩ := qK_tail m (by omega)
    obtain ⟨b1, b2, b3⟩ := qS_tail m (by omega)
    rw [a1, a2, a3, b1, b2, b3]
    obtain ⟨k1, k2⟩ := ftt (vec (wordN qK (3 * m)))
    obtain ⟨s1, s2⟩ := ftt (vec (wordN qS (3 * m)))
    rw [k1, k2, s1, s2, show m + 1 - 3 = (m - 3) + 1 by omega]
    simp only [UV]
    obtain ⟨i1, i2⟩ := ih
    constructor <;> omega

/-- **Theorem 2, exact form.** For `m ≥ 3`, swapping `p_{2m+1}` and `p_{2m+2}` (the `1` and the `4`) in
Knuth's problem-2 order raises the size of the search tree by exactly `18·U_{m-3}`. -/
theorem knuth_swap_gain (m : ℕ) (hm : 3 ≤ m) :
    treeSize (knuthSw m (by omega)) = treeSize (knuth m) + 18 * U (m - 3) := by
  rw [treeSize_eq, treeSize_eq]
  have hk : ∀ k : Fin (3 * m + 1), Nw (List.ofFn (lev (knuthSw m (by omega)) k)) =
      Nw (List.ofFn (lev (knuth m) k)) + if (k : ℕ) = 2 * m + 1 then 18 * U (m - 3) else 0 := by
    intro k
    by_cases h : (k : ℕ) = 2 * m + 1
    · rw [if_pos h, h, lev_knuth, lev_knuthSw]; unfold Nw U; exact (words_gain m hm).1
    · rw [if_neg h, lev_sw m (by omega) k h]; simp
  rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have : (Finset.univ.filter fun k : Fin (3 * m + 1) => (k : ℕ) = 2 * m + 1) = {⟨2 * m + 1, by omega⟩} := by
    ext k; simp [Fin.ext_iff]
  rw [this]; simp

end FibMatch

