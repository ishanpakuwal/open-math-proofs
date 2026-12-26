import Mathlib

/-!
# Counting 321-avoiding and Baxter king permutations
(two problems of Li and Kitaev, King permutations and partially ordered patterns, Integers 2026, A59)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0. Nothing is assumed.
-/

open Finset Equiv

namespace KingPerm
open Classical in
/-- number of permutations of `{0,…,n-1}` with a property -/
noncomputable def cnt (n : ℕ) (P : Perm (Fin n) → Prop) : ℕ := #(univ.filter P)

/-! ### Definitions -/

/-- `π(i+1) = π(i) + 1` -/
def Up {n : ℕ} (π : Perm (Fin n)) (i : ℕ) : Prop := ∃ a b : Fin n, (a:ℕ) = i ∧ (b:ℕ) = i + 1 ∧ (π b : ℕ) = π a + 1
/-- `π(i+1) = π(i) - 1` -/
def Dn {n : ℕ} (π : Perm (Fin n)) (i : ℕ) : Prop := ∃ a b : Fin n, (a:ℕ) = i ∧ (b:ℕ) = i + 1 ∧ (π a : ℕ) = π b + 1

/-- king permutation: neighbouring entries are never consecutive values -/
def King {n : ℕ} (π : Perm (Fin n)) : Prop := ∀ a b : Fin n, (b:ℕ) = a + 1 → 1 < |((π b : ℕ) : ℤ) - (π a : ℕ)|

/-- `π` avoids 321 -/
def Av321 {n : ℕ} (π : Perm (Fin n)) : Prop := ¬ ∃ a b c : Fin n, a < b ∧ b < c ∧ π c < π b ∧ π b < π a

/-- `π` is Baxter: it avoids 2-41-3 and 3-14-2, the two middle entries being adjacent -/
def Baxter {n : ℕ} (π : Perm (Fin n)) : Prop :=
  (¬ ∃ a b c d : Fin n, a < b ∧ (c:ℕ) = b + 1 ∧ c < d ∧ π c < π a ∧ π a < π d ∧ π d < π b) ∧
  ¬ ∃ a b c d : Fin n, a < b ∧ (c:ℕ) = b + 1 ∧ c < d ∧ π b < π d ∧ π d < π a ∧ π a < π c

/-! ### Inserting a point -/

variable {n : ℕ}

/-- insert a new entry with value `v` at position `p` -/
def ins (p v : Fin (n+1)) (τ : Perm (Fin n)) : Perm (Fin (n+1)) :=
  (finSuccEquiv' p).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' v).symm)

lemma ins_self (p v : Fin (n+1)) (τ : Perm (Fin n)) : ins p v τ p = v := by simp [ins]
lemma ins_succAbove (p v : Fin (n+1)) (τ : Perm (Fin n)) (x : Fin n) : ins p v τ (p.succAbove x) = v.succAbove (τ x) := by simp [ins]

lemma ins_inj {p v : Fin (n+1)} {τ τ' : Perm (Fin n)} (h : ins p v τ = ins p v τ') : τ = τ' := by
  ext x; have := congrArg (fun σ => σ (p.succAbove x)) h
  simp only [ins_succAbove] at this; rw [Fin.succAbove_right_injective this]

lemma exists_ins (σ : Perm (Fin (n+1))) (p : Fin (n+1)) : ∃ τ, σ = ins p (σ p) τ := by
  have h : ∀ x : Fin n, ∃ y, (σ p).succAbove y = σ (p.succAbove x) := fun x =>
    Fin.exists_succAbove_eq fun h => Fin.succAbove_ne p x (σ.injective h)
  choose f hf using h
  have hi : Function.Injective f := fun x y h => by
    have := hf x; rw [h, hf y] at this; exact (Fin.succAbove_right_injective (σ.injective this)).symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), Equiv.ext fun x => ?_⟩
  rcases Fin.eq_self_or_eq_succAbove p x with rfl | ⟨y, rfl⟩
  · rw [ins_self]
  · rw [ins_succAbove, Equiv.ofBijective_apply, hf]

lemma val_succAbove (p : Fin (n+1)) (x : Fin n) : (p.succAbove x : ℕ) = if (x:ℕ) < p then (x:ℕ) else x + 1 := by
  unfold Fin.succAbove; simp only [Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp

/-- double the entry at position `i`: it becomes an increasing (`d = true`) or decreasing pair of neighbours -/
def tw (d : Bool) (i : Fin n) (τ : Perm (Fin n)) : Perm (Fin (n+1)) := ins i.succ (if d then (τ i).succ else (τ i).castSucc) τ

lemma tw_spec (d : Bool) (i : Fin n) (τ : Perm (Fin n)) (x : Fin (n+1)) :
    ∃ y : Fin n, (y:ℕ) = (if (x:ℕ) ≤ i then (x:ℕ) else x - 1) ∧ (τ y : ℕ) = (if (tw d i τ x : ℕ) ≤ τ i then (tw d i τ x : ℕ) else tw d i τ x - 1) := by
  rcases Fin.eq_self_or_eq_succAbove i.succ x with rfl | ⟨y, rfl⟩
  · refine ⟨i, by simp, ?_⟩
    unfold tw; rw [ins_self]; cases d <;> simp
  · refine ⟨y, by rw [val_succAbove, Fin.val_succ]; split_ifs <;> omega, ?_⟩
    have hy : (τ y : ℕ) = τ i → (y:ℕ) = i := fun h => congrArg Fin.val (τ.injective (Fin.ext h))
    unfold tw; rw [ins_succAbove, val_succAbove]; cases d <;> simp only [if_true, if_false, Bool.false_eq_true, Fin.val_succ, Fin.val_castSucc] <;> split_ifs <;> omega

lemma tw_lo (d : Bool) (i : Fin n) (τ : Perm (Fin n)) (x : Fin (n+1)) (hx : (x:ℕ) = i) : (tw d i τ x : ℕ) = τ i + if d then 0 else 1 := by
  have : x = i.succ.succAbove i := Fin.ext (by rw [val_succAbove, Fin.val_succ, if_pos (by omega), hx])
  rw [this]; unfold tw; rw [ins_succAbove, val_succAbove]; cases d <;> simp

lemma tw_hi (d : Bool) (i : Fin n) (τ : Perm (Fin n)) (x : Fin (n+1)) (hx : (x:ℕ) = i + 1) : (tw d i τ x : ℕ) = τ i + if d then 1 else 0 := by
  have : x = i.succ := Fin.ext (by rw [Fin.val_succ, hx])
  rw [this]; unfold tw; rw [ins_self]; cases d <;> simp

lemma tw_val (d : Bool) (i : Fin n) (τ : Perm (Fin n)) (x : Fin (n+1)) (h : (tw d i τ x : ℕ) = τ i ∨ (tw d i τ x : ℕ) = τ i + 1) : (x:ℕ) = i ∨ (x:ℕ) = i + 1 := by
  have h1 := tw_lo d i τ i.castSucc (by simp); have h2 := tw_hi d i τ i.succ (by simp)
  have e : tw d i τ x = tw d i τ i.castSucc ∨ tw d i τ x = tw d i τ i.succ := by
    rw [Fin.ext_iff, Fin.ext_iff, h1, h2]; cases d <;> simp <;> omega
  rcases e with e | e
  · left; rw [(tw d i τ).injective e]; simp
  · right; rw [(tw d i τ).injective e]; simp

lemma tw_inj {d : Bool} {i : Fin n} {τ τ' : Perm (Fin n)} (h : tw d i τ = tw d i τ') : τ = τ' := by
  have h1 := tw_hi d i τ i.succ (by simp); have h2 := tw_hi d i τ' i.succ (by simp)
  rw [h, h2] at h1
  have : τ i = τ' i := Fin.ext (by omega)
  unfold tw at h; rw [this] at h; exact ins_inj h

/-- a bond of the given direction -/
def Bd (d : Bool) {n : ℕ} (π : Perm (Fin n)) (i : ℕ) : Prop := if d then Up π i else Dn π i

lemma tw_bond (d : Bool) (i : Fin n) (τ : Perm (Fin n)) : Bd d (tw d i τ) i := by
  have h1 := tw_lo d i τ i.castSucc (by simp); have h2 := tw_hi d i τ i.succ (by simp)
  cases d
  · exact ⟨i.castSucc, i.succ, by simp, by simp, by rw [h1, h2]; simp⟩
  · exact ⟨i.castSucc, i.succ, by simp, by simp, by rw [h1, h2]; simp⟩

lemma tw_surj (d : Bool) (i : Fin n) (σ : Perm (Fin (n+1))) (h : Bd d σ i) : ∃ τ, tw d i τ = σ := by
  obtain ⟨τ, hτ⟩ := exists_ins σ i.succ
  refine ⟨τ, ?_⟩
  have h1 : σ i.castSucc = (σ i.succ).succAbove (τ i) := by
    conv_lhs => rw [hτ]
    rw [← ins_succAbove i.succ]; congr 1
    exact Fin.ext (by rw [val_succAbove]; simp)
  have h2 := congrArg Fin.val h1
  rw [val_succAbove] at h2
  have h3 : ∀ a b : Fin (n+1), (a:ℕ) = i → (b:ℕ) = i+1 → a = i.castSucc ∧ b = i.succ := fun a b ha hb => ⟨Fin.ext (by simp [ha]), Fin.ext (by simp [hb])⟩
  unfold tw; conv_rhs => rw [hτ]
  congr 1
  cases d
  · obtain ⟨a, b, ha, hb, hab⟩ := h
    obtain ⟨rfl, rfl⟩ := h3 a b ha hb
    refine Fin.ext ?_; simp only [Bool.false_eq_true, if_false, Fin.val_castSucc]; split_ifs at h2 <;> omega
  · obtain ⟨a, b, ha, hb, hab⟩ := h
    obtain ⟨rfl, rfl⟩ := h3 a b ha hb
    refine Fin.ext ?_; simp only [if_true, Fin.val_succ]; split_ifs at h2 <;> omega

/-! ### The classes are stable -/

lemma av_tw (i : Fin n) (τ : Perm (Fin n)) : Av321 (tw true i τ) ↔ Av321 τ := by
  unfold Av321; rw [not_iff_not]
  constructor
  · rintro ⟨a, b, c, h1, h2, h3, h4⟩
    simp only [Fin.lt_def] at *
    obtain ⟨a', ha, ha'⟩ := tw_spec true i τ a; obtain ⟨b', hb, hb'⟩ := tw_spec true i τ b; obtain ⟨c', hc, hc'⟩ := tw_spec true i τ c
    have a1 := tw_lo true i τ a; have b1 := tw_lo true i τ b; have c1 := tw_lo true i τ c
    have a2 := tw_hi true i τ a; have b2 := tw_hi true i τ b; have c2 := tw_hi true i τ c
    have a3 := tw_val true i τ a; have b3 := tw_val true i τ b; have c3 := tw_val true i τ c
    simp at a1 a2 b1 b2 c1 c2
    refine ⟨a', b', c', ?_⟩
    generalize (tw true i τ a : ℕ) = A at *; generalize (tw true i τ b : ℕ) = B at *; generalize (tw true i τ c : ℕ) = C at *
    split_ifs at * <;> omega
  · rintro ⟨a, b, c, h1, h2, h3, h4⟩
    refine ⟨i.succ.succAbove a, i.succ.succAbove b, i.succ.succAbove c, ?_⟩
    unfold tw
    simp only [ins_succAbove, Fin.succAbove_lt_succAbove_iff]; exact ⟨h1, h2, h3, h4⟩

lemma lift_mid (d : Bool) (i : Fin n) (τ : Perm (Fin n)) (b : Fin n) : ∃ B : Fin (n+1), (B:ℕ) = (if (b:ℕ) < i then (b:ℕ) else b + 1) ∧
    (τ b : ℕ) = (if (tw d i τ B : ℕ) ≤ τ i then (tw d i τ B : ℕ) else tw d i τ B - 1) := by
  refine ⟨⟨if (b:ℕ) < i then (b:ℕ) else b + 1, by have := b.2; split_ifs <;> omega⟩, rfl, ?_⟩
  obtain ⟨y, h1, h2⟩ := tw_spec d i τ ⟨if (b:ℕ) < i then (b:ℕ) else b + 1, by have := b.2; split_ifs <;> omega⟩
  have : y = b := Fin.ext (by rw [h1]; simp only; split_ifs <;> omega)
  rw [← this]; exact this ▸ h2

lemma lift_oth (d : Bool) (i : Fin n) (τ : Perm (Fin n)) (b : Fin n) : ∃ B : Fin (n+1), (B:ℕ) = (if (b:ℕ) ≤ i then (b:ℕ) else b + 1) ∧
    (τ b : ℕ) = (if (tw d i τ B : ℕ) ≤ τ i then (tw d i τ B : ℕ) else tw d i τ B - 1) := by
  refine ⟨⟨if (b:ℕ) ≤ i then (b:ℕ) else b + 1, by have := b.2; split_ifs <;> omega⟩, rfl, ?_⟩
  obtain ⟨y, h1, h2⟩ := tw_spec d i τ ⟨if (b:ℕ) ≤ i then (b:ℕ) else b + 1, by have := b.2; split_ifs <;> omega⟩
  have : y = b := Fin.ext (by rw [h1]; simp only; split_ifs <;> omega)
  rw [← this]; exact this ▸ h2

/-- two different positions with the same image are the two halves of the doubled entry -/
lemma twins (d : Bool) (i : Fin n) (τ : Perm (Fin n)) {a b : Fin (n+1)} (hab : a < b) {a' b' : Fin n}
    (ha : (a':ℕ) = (if (a:ℕ) ≤ i then (a:ℕ) else a - 1) ∧ (τ a' : ℕ) = (if (tw d i τ a : ℕ) ≤ τ i then (tw d i τ a : ℕ) else tw d i τ a - 1))
    (hb : (b':ℕ) = (if (b:ℕ) ≤ i then (b:ℕ) else b - 1) ∧ (τ b' : ℕ) = (if (tw d i τ b : ℕ) ≤ τ i then (tw d i τ b : ℕ) else tw d i τ b - 1)) :
    ((a':ℕ) < b' ∧ ((tw d i τ a < tw d i τ b ∧ (τ a':ℕ) < τ b') ∨ (tw d i τ b < tw d i τ a ∧ (τ b':ℕ) < τ a'))) ∨
    ((b:ℕ) = a + 1 ∧ ((tw d i τ a : ℕ) + 1 = tw d i τ b ∨ (tw d i τ b : ℕ) + 1 = tw d i τ a)) := by
  have h1 := tw_lo d i τ a; have h2 := tw_hi d i τ b
  have h3 := tw_val d i τ a; have h4 := tw_val d i τ b
  have h5 : (tw d i τ a : ℕ) ≠ tw d i τ b := fun h => hab.ne ((tw d i τ).injective (Fin.ext h))
  simp only [Fin.lt_def] at *
  generalize (tw d i τ a : ℕ) = A at *; generalize (tw d i τ b : ℕ) = B at *
  by_cases h : (a:ℕ) = i ∧ (b:ℕ) = i + 1
  · right; have h1 := h1 h.1; have h2 := h2 h.2
    cases d <;> simp at h1 h2 <;> omega
  · left; obtain ⟨p1, p2⟩ := ha; obtain ⟨p3, p4⟩ := hb
    rw [p2, p4, p1, p3]; clear h1 h2
    constructor
    · split_ifs <;> omega
    · rcases Nat.lt_or_ge A B with h6 | h6
      · left; refine ⟨h6, ?_⟩; split_ifs <;> omega
      · right; refine ⟨by omega, ?_⟩; split_ifs <;> omega

lemma lt_tw (d : Bool) (i : Fin n) (τ : Perm (Fin n)) {A B : Fin (n+1)} {a b : Fin n}
    (ha : (τ a : ℕ) = (if (tw d i τ A : ℕ) ≤ τ i then (tw d i τ A : ℕ) else tw d i τ A - 1))
    (hb : (τ b : ℕ) = (if (tw d i τ B : ℕ) ≤ τ i then (tw d i τ B : ℕ) else tw d i τ B - 1)) (h : τ a < τ b) : tw d i τ A < tw d i τ B := by
  rw [Fin.lt_def] at *; split_ifs at * <;> omega

lemma baxter_tw (d : Bool) (i : Fin n) (τ : Perm (Fin n)) : Baxter (tw d i τ) ↔ Baxter τ := by
  unfold Baxter
  constructor
  · rintro ⟨H1, H2⟩
    refine ⟨fun h => H1 ?_, fun h => H2 ?_⟩ <;>
    · obtain ⟨a, b, c, e, h1, h2, h3, h4, h5, h6⟩ := h
      obtain ⟨A, a1, a2⟩ := lift_oth d i τ a; obtain ⟨B, b1, b2⟩ := lift_mid d i τ b
      obtain ⟨C, c1, c2⟩ := lift_oth d i τ c; obtain ⟨E, e1, e2⟩ := lift_oth d i τ e
      refine ⟨A, B, C, E, ?_⟩
      refine ⟨?_, ?_, ?_, lt_tw d i τ (by assumption) (by assumption) h4, lt_tw d i τ (by assumption) (by assumption) h5, lt_tw d i τ (by assumption) (by assumption) h6⟩ <;>
      · clear a2 b2 c2 e2 h4 h5 h6 H1 H2
        simp only [Fin.lt_def] at *; split_ifs at * <;> omega
  · rintro ⟨H1, H2⟩
    refine ⟨fun h => H1 ?_, fun h => H2 ?_⟩ <;>
    · obtain ⟨a, b, c, e, h1, h2, h3, h4, h5, h6⟩ := h
      obtain ⟨a', a1⟩ := tw_spec d i τ a; obtain ⟨b', b1⟩ := tw_spec d i τ b
      obtain ⟨c', c1⟩ := tw_spec d i τ c; obtain ⟨e', e1⟩ := tw_spec d i τ e
      have t1 := twins d i τ h1 a1 b1; have t2 := twins d i τ (show b < c by simp only [Fin.lt_def]; omega) b1 c1
      have t3 := twins d i τ h3 c1 e1; have t4 := twins d i τ (show a < e by simp only [Fin.lt_def] at *; omega) a1 e1
      have t5 := twins d i τ (show a < c by simp only [Fin.lt_def] at *; omega) a1 c1
      have t6 := twins d i τ (show b < e by simp only [Fin.lt_def] at *; omega) b1 e1
      have p1 := b1.1; have p2 := c1.1
      clear a1 b1 c1 e1
      refine ⟨a', b', c', e', ?_⟩
      simp only [Fin.lt_def] at *
      refine ⟨by omega, ?_, by omega, by omega, by omega, by omega⟩
      have : (b':ℕ) < c' := by omega
      split_ifs at p1 p2 <;> omega


/-! ### Bonds before the doubled entry -/

lemma up_iff {π : Perm (Fin n)} {k : ℕ} (a b : Fin n) (ha : (a:ℕ) = k) (hb : (b:ℕ) = k+1) : Up π k ↔ (π b:ℕ) = π a + 1 := by
  constructor
  · rintro ⟨a', b', h1, h2, h3⟩
    rwa [show a = a' from Fin.ext (by omega), show b = b' from Fin.ext (by omega)]
  · exact fun h => ⟨a, b, ha, hb, h⟩

lemma dn_iff {π : Perm (Fin n)} {k : ℕ} (a b : Fin n) (ha : (a:ℕ) = k) (hb : (b:ℕ) = k+1) : Dn π k ↔ (π a:ℕ) = π b + 1 := by
  constructor
  · rintro ⟨a', b', h1, h2, h3⟩
    rwa [show a = a' from Fin.ext (by omega), show b = b' from Fin.ext (by omega)]
  · exact fun h => ⟨a, b, ha, hb, h⟩

lemma up_dn {π : Perm (Fin n)} {k : ℕ} : ¬ (Up π k ∧ Dn π k) := by
  rintro ⟨⟨a, b, ha, hb, h⟩, h2⟩
  rw [dn_iff a b ha hb] at h2; omega

lemma bd_far (d e : Bool) (i : Fin n) (τ : Perm (Fin n)) (k : ℕ) (hk : k + 1 < i) : Bd e (tw d i τ) k ↔ Bd e τ k := by
  have hn := i.2
  obtain ⟨a, ha⟩ : ∃ a : Fin n, (a:ℕ) = k := ⟨⟨k, by omega⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n, (b:ℕ) = k+1 := ⟨⟨k+1, by omega⟩, rfl⟩
  obtain ⟨A, a1, a2⟩ := lift_oth d i τ a; obtain ⟨B, b1, b2⟩ := lift_oth d i τ b
  rw [if_pos (by omega)] at a1 b1
  have a3 := tw_val d i τ A; have b3 := tw_val d i τ B
  cases e
  · simp only [Bd, Bool.false_eq_true, if_false]
    rw [dn_iff A B (by omega) (by omega), dn_iff a b ha hb, a2, b2]; split_ifs <;> omega
  · simp only [Bd, if_true]
    rw [up_iff A B (by omega) (by omega), up_iff a b ha hb, a2, b2]; split_ifs <;> omega

lemma bd_near (d e : Bool) (i : Fin n) (τ : Perm (Fin n)) (k : ℕ) (hk : k + 1 = i) : Bd e (tw d i τ) k ↔ e = d ∧ Bd d τ k := by
  have hn := i.2
  obtain ⟨a, ha⟩ : ∃ a : Fin n, (a:ℕ) = k := ⟨⟨k, by omega⟩, rfl⟩
  obtain ⟨A, a1, a2⟩ := lift_oth d i τ a; obtain ⟨B, b1, b2⟩ := lift_oth d i τ i
  rw [if_pos (by omega)] at a1 b1
  have a3 := tw_val d i τ A; have b3 := tw_lo d i τ B b1
  cases e <;> cases d <;> simp only [Bd, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, true_and, false_and, iff_false]
  · rw [dn_iff A B (by omega) (by omega), dn_iff a i ha (by omega), a2]; simp at b3; split_ifs <;> omega
  · rw [dn_iff A B (by omega) (by omega)]; simp at b3; omega
  · rw [up_iff A B (by omega) (by omega)]; simp at b3; omega
  · rw [up_iff A B (by omega) (by omega), up_iff a i ha (by omega), a2]; simp at b3; split_ifs <;> omega

/-! ### Counting by the first bond -/

lemma cnt_split (P R : Perm (Fin n) → Prop) : cnt n P = cnt n (fun π => P π ∧ ¬ R π) + cnt n (fun π => P π ∧ R π) := by
  classical
  unfold cnt; rw [← card_filter_add_card_filter_not (s := univ.filter P) R, filter_filter, filter_filter, add_comm]; congr!

lemma cnt_tw (d : Bool) (i : Fin n) (P : Perm (Fin (n+1)) → Prop) (P' : Perm (Fin n) → Prop) (h : ∀ τ, P (tw d i τ) ↔ P' τ) :
    cnt (n+1) (fun σ => P σ ∧ Bd d σ i) = cnt n P' := by
  classical
  unfold cnt; symm
  refine card_bij (fun τ _ => tw d i τ) (fun τ hτ => ?_) (fun τ _ τ' _ e => tw_inj e) (fun σ hσ => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hτ ⊢; exact ⟨(h τ).mpr hτ, tw_bond d i τ⟩
  · simp only [mem_filter, mem_univ, true_and] at hσ
    obtain ⟨τ, rfl⟩ := tw_surj d i σ hσ.2
    exact ⟨τ, by simpa using (h τ).mp hσ.1, rfl⟩

lemma cnt_congr {P R : Perm (Fin n) → Prop} (h : ∀ π, P π ↔ R π) : cnt n P = cnt n R := by
  rw [show P = R from funext fun π => propext (h π)]

section Count
variable (C : ∀ n, Perm (Fin n) → Prop)

/-- members of the class without increasing bonds among the first `j` -/
noncomputable def Q1 (n j : ℕ) : ℕ := cnt n fun π => C n π ∧ ∀ k < j, ¬ Up π k

lemma Q1_step (hC : ∀ n (i : Fin n) τ, C (n+1) (tw true i τ) ↔ C n τ) (n j : ℕ) (hj : j < n) :
    Q1 C (n+1) j = Q1 C (n+1) (j+1) + Q1 C n j := by
  unfold Q1
  rw [cnt_split _ fun π => Up π j]
  congr 1
  · refine cnt_congr fun π => ?_
    rw [Nat.forall_lt_succ_right]; tauto
  · refine cnt_tw true ⟨j, hj⟩ _ _ fun τ => ?_
    rw [hC]
    refine and_congr_right fun _ => forall₂_congr fun k hk => not_congr ?_
    rcases Nat.lt_or_ge (k+1) j with h | h
    · exact bd_far true true ⟨j, hj⟩ τ k h
    · exact (bd_near true true ⟨j, hj⟩ τ k (by simp only; omega)).trans (by simp [Bd])

/-- members of the class without bonds among the first `j` -/
noncomputable def Q2 (n j : ℕ) : ℕ := cnt n fun π => C n π ∧ ∀ k < j, ¬ Up π k ∧ ¬ Dn π k

/-- … and with a bond at `j` -/
noncomputable def R2 (n j : ℕ) : ℕ := cnt n fun π => (C n π ∧ ∀ k < j, ¬ Up π k ∧ ¬ Dn π k) ∧ (Up π j ∨ Dn π j)

lemma Q2_step (n j : ℕ) : Q2 C n j = Q2 C n (j+1) + R2 C n j := by
  unfold Q2 R2
  rw [cnt_split _ fun π => Up π j ∨ Dn π j]
  congr 1
  refine cnt_congr fun π => ?_
  rw [Nat.forall_lt_succ_right]; tauto

lemma R2_split (n j : ℕ) : R2 C n j = cnt n (fun π => (C n π ∧ ∀ k < j, ¬ Up π k ∧ ¬ Dn π k) ∧ Bd true π j) + cnt n (fun π => (C n π ∧ ∀ k < j, ¬ Up π k ∧ ¬ Dn π k) ∧ Bd false π j) := by
  unfold R2
  rw [cnt_split _ fun π => Dn π j]
  congr 1 <;> refine cnt_congr fun π => ?_ <;> have := up_dn (π := π) (k := j) <;> simp only [Bd, if_true, Bool.false_eq_true, if_false] <;> tauto

variable (hC : ∀ n (d : Bool) (i : Fin n) τ, C (n+1) (tw d i τ) ↔ C n τ)
include hC

lemma R2_zero (n : ℕ) (hn : 0 < n) : R2 C (n+1) 0 = 2 * Q2 C n 0 := by
  rw [R2_split, two_mul]
  congr 1 <;> exact cnt_tw _ ⟨0, hn⟩ _ _ fun τ => by rw [hC]; simp

lemma R2_succ (n j : ℕ) (hj : j + 1 < n) : R2 C (n+1) (j+1) = 2 * Q2 C n (j+1) + R2 C n j := by
  have key : ∀ d : Bool, cnt (n+1) (fun π => (C (n+1) π ∧ ∀ k < j+1, ¬ Up π k ∧ ¬ Dn π k) ∧ Bd d π (j+1)) =
      Q2 C n (j+1) + cnt n (fun π => (C n π ∧ ∀ k < j, ¬ Up π k ∧ ¬ Dn π k) ∧ Bd (!d) π j) := by
    intro d
    rw [cnt_tw d ⟨j+1, hj⟩ _ (fun τ => (C n τ ∧ ∀ k < j, ¬ Up τ k ∧ ¬ Dn τ k) ∧ ¬ Bd d τ j) fun τ => ?_]
    · rw [cnt_split _ fun π => Bd (!d) π j]
      unfold Q2
      congr 1 <;> refine cnt_congr fun π => ?_ <;> have := up_dn (π := π) (k := j)
      · rw [Nat.forall_lt_succ_right]
        cases d <;> simp only [Bd, if_true, Bool.false_eq_true, if_false, Bool.not_true, Bool.not_false] <;> tauto
      · cases d <;> simp only [Bd, if_true, Bool.false_eq_true, if_false, Bool.not_true, Bool.not_false] <;> tauto
    · rw [hC, Nat.forall_lt_succ_right, and_assoc]
      refine and_congr_right fun _ => and_congr (forall₂_congr fun k hk => and_congr (not_congr ?_) (not_congr ?_)) ?_
      · exact bd_far d true ⟨j+1, hj⟩ τ k (by simp only; omega)
      · exact bd_far d false ⟨j+1, hj⟩ τ k (by simp only; omega)
      · have h1 := bd_near d true ⟨j+1, hj⟩ τ j rfl; have h2 := bd_near d false ⟨j+1, hj⟩ τ j rfl
        cases d <;> simp only [Bd, if_true, Bool.false_eq_true, if_false, true_and, false_and, iff_false, Bool.true_eq_false] at h1 h2 ⊢ <;> tauto
  rw [R2_split, key, key, R2_split C n j]; simp only [Bool.not_true, Bool.not_false]; ring

end Count

/-! ### Power series -/

section Series
open PowerSeries

lemma sum_ext {w : ℚ⟦X⟧} (hw : constantCoeff w = 0) (b : ℕ → ℚ) (n N : ℕ) (h : n ≤ N) :
    ∑ k ∈ range N, coeff n (w^(k+1)) * b k = ∑ k ∈ range n, coeff n (w^(k+1)) * b k := by
  symm; refine sum_subset (range_subset_range.mpr h) fun k _ hk => ?_
  rw [mem_range, not_lt] at hk
  rw [coeff_of_lt_order, zero_mul]
  refine lt_of_lt_of_le ?_ (le_order_pow_of_constantCoeff_eq_zero (k+1) hw)
  exact_mod_cast Nat.lt_succ_of_le hk

/-- the coefficients of `f(w)` -/
lemma coeff_subst_pos {w : ℚ⟦X⟧} (hw : constantCoeff w = 0) (b : ℕ → ℚ) (n : ℕ) :
    coeff (n+1) ((PowerSeries.mk b).subst w) = ∑ k ∈ range (n+1), coeff (n+1) (w^(k+1)) * b (k+1) := by
  rw [PowerSeries.coeff_subst' (HasSubst.of_constantCoeff_zero' hw)]
  rw [finsum_eq_sum_of_support_subset (s := range (n+2))]
  · rw [sum_range_succ']; simp [mul_comm]
  · intro k hk
    simp only [coe_range, Set.mem_Iio]
    by_contra h
    apply hk
    show coeff k (PowerSeries.mk b) • coeff (n+1) (w^k) = 0
    rw [coeff_of_lt_order (n := n+1) (φ := w^k), smul_zero]
    refine lt_of_lt_of_le ?_ (le_order_pow_of_constantCoeff_eq_zero k hw)
    exact_mod_cast (by omega : n+1 < k)

lemma coeff_zero_subst {w : ℚ⟦X⟧} (hw : constantCoeff w = 0) (b : ℕ → ℚ) : coeff 0 ((PowerSeries.mk b).subst w) = b 0 := by
  rw [PowerSeries.coeff_subst' (HasSubst.of_constantCoeff_zero' hw), finsum_eq_single _ 0]
  · simp
  · intro k hk; simp [hw, hk]

lemma one_add_inv : (1 + X : ℚ⟦X⟧) * (1 + X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)

/-- `x(1-x)/(1+x)` -/
noncomputable def wB : ℚ⟦X⟧ := X * (1 - X) * (1 + X)⁻¹
/-- `x/(1+x)` -/
noncomputable def wI : ℚ⟦X⟧ := X * (1 + X)⁻¹

lemma wB0 : constantCoeff wB = 0 := by simp [wB]
lemma wI0 : constantCoeff wI = 0 := by simp [wI]

lemma wB_rec (j k : ℕ) : coeff (j+2) (wB^(k+1)) + coeff (j+1) (wB^(k+1)) = coeff (j+1) (wB^k) - coeff j (wB^k) := by
  have h : wB^(k+1) * (1 + X) = X * (wB^k) - X * (X * wB^k) := by
    rw [pow_succ]; nth_rw 2 [wB]; linear_combination (wB^k * X * (1 - X)) * one_add_inv
  have := congrArg (coeff (j+2)) h
  rwa [mul_add, mul_one, map_add, coeff_succ_mul_X, map_sub, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul] at this

lemma wI_rec (j k : ℕ) : coeff (j+1) (wI^(k+1)) + coeff j (wI^(k+1)) = coeff j (wI^k) := by
  have h : wI^(k+1) * (1 + X) = X * (wI^k) := by
    rw [pow_succ]; nth_rw 2 [wI]; linear_combination (wI^k * X) * one_add_inv
  have := congrArg (coeff (j+1)) h
  rwa [mul_add, mul_one, map_add, coeff_succ_mul_X, coeff_succ_X_mul] at this

noncomputable def uu (w : ℚ⟦X⟧) (b : ℕ → ℚ) (j m : ℕ) : ℚ := ∑ k ∈ range (j+1), coeff (j+1) (w^(k+1)) * b (k+1+m)

lemma uu_big {w : ℚ⟦X⟧} (hw : constantCoeff w = 0) (b : ℕ → ℚ) (j m N : ℕ) (h : j + 1 ≤ N) :
    uu w b j m = ∑ k ∈ range N, coeff (j+1) (w^(k+1)) * b (k+1+m) := (sum_ext hw (fun k => b (k+1+m)) (j+1) N h).symm

lemma uuB_rec (b : ℕ → ℚ) (j m : ℕ) : uu wB b (j+2) m + uu wB b (j+1) m = uu wB b (j+1) (m+1) - uu wB b j (m+1) := by
  rw [uu_big wB0 b (j+2) m (j+3) (by omega), uu_big wB0 b (j+1) m (j+3) (by omega), uu_big wB0 b (j+1) (m+1) (j+2) (by omega),
    uu_big wB0 b j (m+1) (j+2) (by omega), ← sum_add_distrib, ← sum_sub_distrib, sum_range_succ']
  have h0 : coeff (j+2+1) (wB^(0+1)) * b (0+1+m) + coeff (j+1+1) (wB^(0+1)) * b (0+1+m) = 0 := by
    rw [← add_mul, wB_rec (j+1) 0]; simp [coeff_one]
  rw [h0, add_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [← add_mul, wB_rec (j+1) (k+1), sub_mul, show k+1+1+m = k+1+(m+1) by ring]

lemma uuI_rec (b : ℕ → ℚ) (j m : ℕ) : uu wI b (j+1) m = uu wI b j (m+1) - uu wI b j m := by
  rw [eq_sub_iff_add_eq, uu_big wI0 b (j+1) m (j+2) (by omega), uu_big wI0 b j m (j+2) (by omega), uu_big wI0 b j (m+1) (j+1) (by omega),
    ← sum_add_distrib, sum_range_succ']
  have h0 : coeff (j+1+1) (wI^(0+1)) * b (0+1+m) + coeff (j+1) (wI^(0+1)) * b (0+1+m) = 0 := by
    rw [← add_mul, wI_rec (j+1) 0]; simp [coeff_one]
  rw [h0, add_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [← add_mul, wI_rec (j+1) (k+1), show k+1+1+m = k+1+(m+1) by ring]

/-- `K(x) = C(x(1-x)/(1+x))` for every class that is stable under doubling an entry in either direction -/
theorem both_bonds (C : ∀ n, Perm (Fin n) → Prop) (hC : ∀ n (d : Bool) (i : Fin n) τ, C (n+1) (tw d i τ) ↔ C n τ) :
    (PowerSeries.mk fun n => (cnt n fun π => C n π ∧ ∀ k, ¬ Up π k ∧ ¬ Dn π k : ℚ)) = (PowerSeries.mk fun n => (cnt n (C n) : ℚ)).subst wB := by
  set b : ℕ → ℚ := fun n => (cnt n (C n) : ℚ) with hb
  have q0 : ∀ n, (Q2 C n 0 : ℚ) = b n := fun n => by simp only [hb, Q2]; congr 1; exact cnt_congr fun π => by simp
  have c21 : coeff 2 (wB^1) = -2 := by
    have h1 := wB_rec 0 0; have h2 : coeff 1 (wB^1) = 1 := by
      simp [wB, mul_assoc, coeff_succ_X_mul]
    simp [coeff_one] at h1; rw [pow_one] at h2 ⊢; rw [h2] at h1; linarith
  have c11 : coeff 1 (wB^1) = 1 := by simp [wB, mul_assoc, coeff_succ_X_mul]
  have c22 : coeff 2 (wB^2) = 1 := by
    have h1 := wB_rec 0 1
    have h2 : coeff 1 (wB^2) = 0 := coeff_of_lt_order _ (lt_of_lt_of_le (by norm_num) (le_order_pow_of_constantCoeff_eq_zero 2 wB0))
    simp only [zero_add, Nat.reduceAdd] at h1; rw [h2, c11] at h1; simpa [wB0] using h1
  have key : ∀ j, ∀ m, (Q2 C (j+1+m) j : ℚ) = uu wB b j m ∧ (R2 C (j+2+m) j : ℚ) = uu wB b j (m+1) - uu wB b (j+1) m := by
    intro j
    induction j with
    | zero =>
      intro m
      have h := R2_zero C hC (m+1) (by omega)
      have e1 : ∀ m, uu wB b 0 m = b (m+1) := fun m => by simp only [uu, zero_add, sum_range_one, c11, one_mul]; rw [add_comm]
      have e2 : uu wB b 1 m = -2 * b (m+1) + b (m+2) := by
        simp only [uu, sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceAdd, c21, c22, one_mul]
        rw [add_comm 1 m, add_comm 2 m]
      refine ⟨by rw [q0, e1]; congr 1; ring, ?_⟩
      rw [show 0+2+m = m+1+1 by ring, h, e1, e2]; push_cast; rw [q0]; ring
    | succ j ih =>
      intro m
      have h1 := Q2_step C (j+2+m) j
      have h2 := R2_succ C hC (j+2+m) j (by omega)
      have h3 : (Q2 C (j+1+1+m) (j+1) : ℚ) = uu wB b (j+1) m := by
        have a := (ih (m+1)).1; have c := (ih m).2
        rw [show j+1+(m+1) = j+2+m by ring] at a
        have h1' : (Q2 C (j+2+m) j : ℚ) = Q2 C (j+2+m) (j+1) + R2 C (j+2+m) j := by exact_mod_cast h1
        rw [show j+1+1+m = j+2+m by ring]; linarith
      refine ⟨h3, ?_⟩
      have h2' : (R2 C (j+2+m+1) (j+1) : ℚ) = 2 * Q2 C (j+2+m) (j+1) + R2 C (j+2+m) j := by exact_mod_cast h2
      rw [show j+1+2+m = j+2+m+1 by ring, h2', (ih m).2]
      rw [show j+1+1+m = j+2+m by ring] at h3
      have := uuB_rec b j m
      rw [h3]; linarith
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_subst wB0, coeff_mk]; simp only [hb]; congr 1
    exact cnt_congr fun π => and_iff_left fun k => ⟨fun ⟨a, _⟩ => a.elim0, fun ⟨a, _⟩ => a.elim0⟩
  | succ n =>
    rw [coeff_subst_pos wB0, coeff_mk]
    have := (key n 0).1
    simp only [uu, add_zero] at this
    rw [← this]; congr 1; unfold Q2
    refine cnt_congr fun π => and_congr_right fun _ => ⟨fun h k _ => h k, fun h k => ?_⟩
    by_cases hk : k < n
    · exact h k hk
    · exact ⟨fun ⟨a, c, _, h2, _⟩ => by have := c.2; omega, fun ⟨a, c, _, h2, _⟩ => by have := c.2; omega⟩

/-- the same with increasing bonds only -/
theorem inc_bonds (C : ∀ n, Perm (Fin n) → Prop) (hC : ∀ n (i : Fin n) τ, C (n+1) (tw true i τ) ↔ C n τ) :
    (PowerSeries.mk fun n => (cnt n fun π => C n π ∧ ∀ k, ¬ Up π k : ℚ)) = (PowerSeries.mk fun n => (cnt n (C n) : ℚ)).subst wI := by
  set b : ℕ → ℚ := fun n => (cnt n (C n) : ℚ) with hb
  have key : ∀ j, ∀ m, (Q1 C (j+1+m) j : ℚ) = uu wI b j m := by
    intro j
    induction j with
    | zero =>
      intro m
      have c11 : coeff 1 (wI^1) = 1 := by simp [wI, coeff_succ_X_mul]
      simp only [uu, zero_add, sum_range_one, c11, one_mul, hb, Q1]; congr 1
      exact cnt_congr fun π => by simp
    | succ j ih =>
      intro m
      have h1 := Q1_step C hC (j+1+m) j (by omega)
      have h1' : (Q1 C (j+1+m+1) j : ℚ) = Q1 C (j+1+m+1) (j+1) + Q1 C (j+1+m) j := by exact_mod_cast h1
      have a := ih (m+1); have c := ih m
      rw [show j+1+(m+1) = j+1+m+1 by ring] at a
      rw [show j+1+1+m = j+1+m+1 by ring, uuI_rec]; linarith
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_subst wI0, coeff_mk]; simp only [hb]; congr 1
    exact cnt_congr fun π => and_iff_left fun k ⟨a, _⟩ => a.elim0
  | succ n =>
    rw [coeff_subst_pos wI0, coeff_mk]
    have := key n 0
    simp only [uu, add_zero] at this
    rw [← this]; congr 1; unfold Q1
    refine cnt_congr fun π => and_congr_right fun _ => ⟨fun h k _ => h k, fun h k => ?_⟩
    by_cases hk : k < n
    · exact h k hk
    · exact fun ⟨a, c, _, h2, _⟩ => by have := c.2; omega

lemma king_iff {n : ℕ} (π : Perm (Fin n)) : King π ↔ ∀ k, ¬ Up π k ∧ ¬ Dn π k := by
  constructor
  · intro h k
    constructor <;>
    · rintro ⟨a, b, ha, hb, hab⟩
      have := h a b (by omega); rw [hab] at this; push_cast at this
      first | (rw [show ((π a:ℕ):ℤ) + 1 - (π a:ℕ) = 1 by ring] at this; simp at this) | (rw [show ((π b:ℕ):ℤ) - ((π b:ℕ) + 1) = -1 by ring] at this; simp at this)
  · intro h a b hab
    have h1 := (h a).1; have h2 := (h a).2
    rw [up_iff a b rfl hab] at h1; rw [dn_iff a b rfl hab] at h2
    have h3 : (π a:ℕ) ≠ π b := fun e => by have := congrArg Fin.val (π.injective (Fin.ext e)); omega
    rw [lt_abs]; omega

/-- **Theorem 2.** The generating function of Baxter king permutations is `B(x(1-x)/(1+x))`, where `B` is that of Baxter permutations. -/
theorem baxter_king :
    (PowerSeries.mk fun n => (cnt n fun π => Baxter π ∧ King π : ℚ)) =
      (PowerSeries.mk fun n => (cnt n fun π => Baxter π : ℚ)).subst (X * (1 - X) * (1 + X)⁻¹ : ℚ⟦X⟧) := by
  rw [show (X * (1 - X) * (1 + X)⁻¹ : ℚ⟦X⟧) = wB from rfl, ← both_bonds (fun n π => Baxter π) fun n d i τ => baxter_tw d i τ]
  congr 1; funext n; congr 1; exact cnt_congr fun π => and_congr_right fun _ => king_iff π

end Series

/-! ### 321-avoiding permutations are counted by the Catalan numbers -/

/-- the last `t` entries are increasing -/
def Inc {n : ℕ} (t : ℕ) (π : Perm (Fin n)) : Prop := ∀ a b : Fin n, n ≤ (a:ℕ) + t → a < b → π a < π b

lemma cnt_ins (n : ℕ) (P : Perm (Fin (n+1)) → Prop) (P' : Fin (n+1) → Perm (Fin n) → Prop) (h : ∀ p τ, P (ins p (Fin.last n) τ) ↔ P' p τ) :
    cnt (n+1) P = ∑ p, cnt n (P' p) := by
  classical
  unfold cnt
  rw [card_eq_sum_card_fiberwise (f := fun π : Perm (Fin (n+1)) => π.symm (Fin.last n)) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun p _ => ?_
  symm
  refine card_bij (fun τ _ => ins p (Fin.last n) τ) (fun τ hτ => ?_) (fun τ _ τ' _ e => ins_inj e) (fun σ hσ => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    exact ⟨(h p τ).mpr hτ, by rw [Equiv.symm_apply_eq, ins_self]⟩
  · simp only [mem_filter, mem_univ, true_and] at hσ
    obtain ⟨h1, h2⟩ := hσ
    rw [Equiv.symm_apply_eq] at h2
    obtain ⟨τ, hτ⟩ := exists_ins σ p
    rw [← h2] at hτ
    exact ⟨τ, by simp only [mem_filter, mem_univ, true_and]; rw [← h, ← hτ]; exact h1, hτ.symm⟩

lemma ins_last (p : Fin (n+1)) (τ : Perm (Fin n)) (x : Fin n) : (ins p (Fin.last n) τ (p.succAbove x) : ℕ) = τ x := by
  rw [ins_succAbove, val_succAbove, if_pos (by simp)]

lemma av_ins (p : Fin (n+1)) (τ : Perm (Fin n)) : Av321 (ins p (Fin.last n) τ) ↔ Av321 τ ∧ Inc (n - p) τ := by
  have hp := p.2
  constructor
  · intro h
    refine ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => h ⟨p.succAbove a, p.succAbove b, p.succAbove c, by simpa using h1, by simpa using h2, by rw [Fin.lt_def, ins_last, ins_last]; exact h3, by rw [Fin.lt_def, ins_last, ins_last]; exact h4⟩, fun a b ha hab => ?_⟩
    · by_contra hc
      have h1 : τ b < τ a := lt_of_le_of_ne (not_lt.mp hc) fun e => hab.ne' (τ.injective e)
      refine h ⟨p, p.succAbove a, p.succAbove b, ?_, by simpa using hab, ?_, ?_⟩
      · rw [Fin.lt_def, val_succAbove, if_neg (by omega)]; omega
      · rw [Fin.lt_def, ins_last, ins_last]; exact h1
      · rw [Fin.lt_def, ins_last, ins_self]; simp
  · rintro ⟨h1, h2⟩ ⟨a, b, c, hab, hbc, h3, h4⟩
    have hb : b ≠ p := by rintro rfl; rw [ins_self] at h4; exact absurd h4 (not_lt.mpr (Fin.le_last _))
    have hc : c ≠ p := by rintro rfl; rw [ins_self] at h3; exact absurd h3 (not_lt.mpr (Fin.le_last _))
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hb; obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hc
    rw [Fin.succAbove_lt_succAbove_iff] at hbc
    rw [Fin.lt_def, ins_last, ins_last] at h3
    by_cases ha : a = p
    · subst ha
      rw [Fin.lt_def, val_succAbove] at hab
      have : (a:ℕ) ≤ b := by split_ifs at hab <;> omega
      have := h2 b c (by omega) hbc
      rw [Fin.lt_def] at this; omega
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha
      rw [Fin.succAbove_lt_succAbove_iff] at hab
      rw [Fin.lt_def, ins_last, ins_last] at h4
      exact h1 ⟨a, b, c, hab, hbc, h3, h4⟩

/-- 321-avoiding permutations whose last `t` entries increase -/
noncomputable def GG (n t : ℕ) : ℕ := cnt n fun π => Av321 π ∧ Inc t π

lemma cnt_false {P : Perm (Fin n) → Prop} (h : ∀ π, ¬ P π) : cnt n P = 0 := by
  classical
  unfold cnt; rw [card_eq_zero, filter_eq_empty_iff]; exact fun π _ => h π

lemma GG_rec (n t : ℕ) (ht : t ≤ n) : GG (n+1) (t+1) = ∑ s ∈ Ico t (n+1), GG n s := by
  unfold GG
  rw [cnt_ins n _ (fun p τ => Av321 (ins p (Fin.last n) τ) ∧ Inc (t+1) (ins p (Fin.last n) τ)) (fun _ _ => Iff.rfl)]
  rw [Fin.sum_univ_castSucc]
  have hl : cnt n (fun τ => Av321 (ins (Fin.last n) (Fin.last n) τ) ∧ Inc (t+1) (ins (Fin.last n) (Fin.last n) τ)) = cnt n (fun π => Av321 π ∧ Inc t π) := by
    refine cnt_congr fun τ => ?_
    rw [av_ins, and_assoc]
    refine and_congr_right fun _ => ⟨fun h a b ha hab => ?_, fun h => ⟨fun a b ha hab => ?_, fun a b ha hab => ?_⟩⟩
    · have := h.2 ((Fin.last n).succAbove a) ((Fin.last n).succAbove b) (by rw [val_succAbove, if_pos (by simp)]; omega) (by simpa using hab)
      rw [Fin.lt_def, ins_last, ins_last] at this; exact this
    · have := a.2; simp at ha; omega
    · have hb : a ≠ Fin.last n := fun e => absurd hab (by rw [e]; exact not_lt.mpr (Fin.le_last _))
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hb
      by_cases hb : b = Fin.last n
      · subst hb; rw [Fin.lt_def, ins_last, ins_self]; simp
      · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hb
        rw [Fin.lt_def, ins_last, ins_last]
        rw [val_succAbove, if_pos (by simp)] at ha
        exact h a b (by omega) (by simpa using hab)
  rw [hl, sum_eq_sum_Ico_succ_bot (by omega), add_comm]
  congr 1
  have h1 : ∀ p : Fin n, cnt n (fun τ => Av321 (ins p.castSucc (Fin.last n) τ) ∧ Inc (t+1) (ins p.castSucc (Fin.last n) τ)) =
      if t < n - p then cnt n (fun π => Av321 π ∧ Inc (n-p) π) else 0 := by
    intro p
    have hp := p.2
    split_ifs with h
    · refine cnt_congr fun τ => ?_
      rw [av_ins]; simp only [Fin.val_castSucc]
      refine and_iff_left_of_imp fun ⟨_, h2⟩ a b ha hab => ?_
      rw [Fin.lt_def] at hab
      have e1 : a ≠ p.castSucc := fun e => by have := congrArg Fin.val e; simp at this; omega
      have e2 : b ≠ p.castSucc := fun e => by have := congrArg Fin.val e; simp at this; omega
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq e1; obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq e2
      rw [← Fin.lt_def, Fin.succAbove_lt_succAbove_iff] at hab
      rw [Fin.lt_def, ins_last, ins_last]
      rw [val_succAbove] at ha
      exact h2 a b (by split_ifs at ha <;> omega) hab
    · refine cnt_false fun τ ⟨_, h2⟩ => ?_
      have := h2 p.castSucc p.succ (by simp only [Fin.val_castSucc]; omega) (by simp [Fin.lt_def])
      rw [ins_self] at this; exact absurd this (not_lt.mpr (Fin.le_last _))
  rw [sum_congr rfl fun p _ => h1 p, Fin.sum_univ_eq_sum_range (fun p => if t < n - p then cnt n (fun π => Av321 π ∧ Inc (n-p) π) else 0) n,
    ← sum_filter]
  refine sum_nbij' (fun p => n - p) (fun s => n - s) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simp at hp ⊢; omega
  · intro p hp; simp at hp ⊢; omega
  · intro p hp; simp at hp ⊢; omega
  · intro p hp; simp at hp ⊢; omega
  · intro p _; rfl

section Series2
open PowerSeries

/-- the Catalan series -/
noncomputable def cc : ℚ⟦X⟧ := PowerSeries.mk fun n => (catalan n : ℚ)

lemma cc_eq : cc = 1 + X * (cc * cc) := by
  ext n
  cases n with
  | zero => simp [cc]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_mul]; simp only [cc, coeff_mk, coeff_one, Nat.succ_ne_zero, if_false, zero_add]
    rw [catalan_succ']; push_cast; rfl

lemma tele (t N : ℕ) (h : t ≤ N) : (X * cc)^t * cc * cc = ∑ s ∈ Ico t N, (X * cc)^s * cc + (X * cc)^N * cc * cc := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    rw [sum_Ico_succ_top h, ih]
    have : (X * cc)^N * cc * cc = (X*cc)^N * cc + (X*cc)^(N+1) * cc * cc := by
      nth_rw 3 [cc_eq]; ring
    rw [this]; ring

lemma GG_coeff : ∀ n t, t ≤ n → (GG n t : ℚ) = coeff n ((X * cc)^t * cc) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have : t = 0 := by omega
    subst this
    have : GG 0 0 = 1 := by
      classical
      unfold GG cnt
      rw [card_eq_one]
      refine ⟨1, ?_⟩
      ext π
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨fun ⟨a, _⟩ => a.elim0, fun a => a.elim0⟩⟩
    rw [this]; simp [cc]
  | succ n ih =>
    have step : ∀ t ≤ n, (GG (n+1) (t+1) : ℚ) = coeff n ((X * cc)^t * cc * cc) := by
      intro t ht
      rw [GG_rec n t ht, tele t (n+1) (by omega), map_add, map_sum]
      have : coeff n ((X * cc)^(n+1) * cc * cc) = 0 := by
        rw [mul_pow, mul_assoc, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
      rw [this, add_zero]; push_cast
      exact sum_congr rfl fun s hs => ih s (by have := (mem_Ico.mp hs).2; omega)
    intro t ht
    cases t with
    | zero =>
      have : GG (n+1) 0 = GG (n+1) 1 := cnt_congr fun π => and_congr_right fun _ =>
        ⟨fun _ a b h1 h2 => by have := b.2; rw [Fin.lt_def] at h2; omega, fun _ a b h1 h2 => by have := a.2; omega⟩
      rw [this, step 0 (by omega), pow_zero, one_mul]
      nth_rw 3 [cc_eq]
      rw [map_add, coeff_succ_X_mul]; simp [coeff_one]
    | succ t =>
      rw [step t (by omega), pow_succ, show (X * cc)^t * (X * cc) * cc = X * ((X * cc)^t * cc * cc) by ring, coeff_succ_X_mul]

/-- 321-avoiding permutations are counted by the Catalan numbers -/
theorem card_av (n : ℕ) : cnt n (fun π => Av321 π) = catalan n := by
  have h := GG_coeff n 0 (Nat.zero_le _)
  rw [pow_zero, one_mul, cc, coeff_mk] at h
  have h2 : GG n 0 = cnt n (fun π => Av321 π) := cnt_congr fun π => and_iff_left fun a b h1 _ => by have := a.2; omega
  rw [h2] at h; exact_mod_cast h

end Series2

/-! ### Splitting at the first decreasing bond -/

/-- `α ⊕ 21 ⊕ β` -/
def glue {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j)) : Perm (Fin (i+2+j)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr (finSumFinEquiv.permCongr (Equiv.sumCongr α (Equiv.swap 0 1))) β)

section Glue
variable {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j))

lemma glue1 (x : Fin (i+2+j)) (a : Fin i) (h : (x:ℕ) = a) : (glue α β x : ℕ) = α a := by
  have : x = finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl a))) := Fin.ext (by simp [h])
  rw [this]; simp only [glue, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]; simp
lemma glue2 (x : Fin (i+2+j)) (h : (x:ℕ) = i) : (glue α β x : ℕ) = i + 1 := by
  have : x = finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr 0))) := Fin.ext (by simp [h])
  rw [this]; simp only [glue, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]; simp
lemma glue3 (x : Fin (i+2+j)) (h : (x:ℕ) = i + 1) : (glue α β x : ℕ) = i := by
  have : x = finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr 1))) := Fin.ext (by simp [h])
  rw [this]; simp only [glue, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]; simp
lemma glue4 (x : Fin (i+2+j)) (a : Fin j) (h : (x:ℕ) = i + 2 + a) : (glue α β x : ℕ) = i + 2 + β a := by
  have : x = finSumFinEquiv (Sum.inr a) := Fin.ext (by simp [h])
  rw [this]; simp only [glue, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]; simp

/-- the four kinds of positions -/
lemma glue_cases (x : Fin (i+2+j)) : (∃ a : Fin i, (x:ℕ) = a ∧ (glue α β x : ℕ) = α a) ∨ ((x:ℕ) = i ∧ (glue α β x : ℕ) = i + 1) ∨
    ((x:ℕ) = i + 1 ∧ (glue α β x : ℕ) = i) ∨ ∃ a : Fin j, (x:ℕ) = i + 2 + a ∧ (glue α β x : ℕ) = i + 2 + β a := by
  have hx := x.2
  by_cases h1 : (x:ℕ) < i
  · exact Or.inl ⟨⟨x, h1⟩, rfl, glue1 α β x ⟨x, h1⟩ rfl⟩
  · by_cases h2 : (x:ℕ) = i
    · exact Or.inr (Or.inl ⟨h2, glue2 α β x h2⟩)
    · by_cases h3 : (x:ℕ) = i + 1
      · exact Or.inr (Or.inr (Or.inl ⟨h3, glue3 α β x h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨x - (i+2), by omega⟩, by simp only; omega, glue4 α β x _ (by simp only; omega)⟩))

lemma glue_inj {α α' : Perm (Fin i)} {β β' : Perm (Fin j)} (h : glue α β = glue α' β') : α = α' ∧ β = β' := by
  constructor
  · ext a
    have h1 := glue1 α β ⟨a, by have := a.2; omega⟩ a rfl; have h2 := glue1 α' β' ⟨a, by have := a.2; omega⟩ a rfl
    rw [h] at h1; omega
  · ext a
    have h1 := glue4 α β ⟨i+2+a, by have := a.2; omega⟩ a rfl; have h2 := glue4 α' β' ⟨i+2+a, by have := a.2; omega⟩ a rfl
    rw [h] at h1; omega

lemma glue_av : Av321 (glue α β) ↔ Av321 α ∧ Av321 β := by
  constructor
  · intro h
    refine ⟨fun ⟨a, b, c, h1, h2, h3, h4⟩ => h ?_, fun ⟨a, b, c, h1, h2, h3, h4⟩ => h ?_⟩
    · refine ⟨⟨a, by have := a.2; omega⟩, ⟨b, by have := b.2; omega⟩, ⟨c, by have := c.2; omega⟩, h1, h2, ?_, ?_⟩
      · rw [Fin.lt_def, glue1 α β _ c rfl, glue1 α β _ b rfl]; exact h3
      · rw [Fin.lt_def, glue1 α β _ b rfl, glue1 α β _ a rfl]; exact h4
    · rw [Fin.lt_def] at h1 h2 h3 h4
      refine ⟨⟨i+2+a, by have := a.2; omega⟩, ⟨i+2+b, by have := b.2; omega⟩, ⟨i+2+c, by have := c.2; omega⟩, ?_, ?_, ?_, ?_⟩
      · rw [Fin.lt_def]; simp only; omega
      · rw [Fin.lt_def]; simp only; omega
      · rw [Fin.lt_def, glue4 α β _ c rfl, glue4 α β _ b rfl]; omega
      · rw [Fin.lt_def, glue4 α β _ b rfl, glue4 α β _ a rfl]; omega
  · rintro ⟨h1, h2⟩ ⟨a, b, c, hab, hbc, h3, h4⟩
    rw [Fin.lt_def] at hab hbc h3 h4
    rcases glue_cases α β a with ⟨a', a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a', a1, a2⟩ <;>
    rcases glue_cases α β b with ⟨b', b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b', b1, b2⟩ <;>
    rcases glue_cases α β c with ⟨c', c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c', c1, c2⟩ <;>
    first
      | (exfalso; omega)
      | exact h1 ⟨a', b', c', by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega⟩
      | exact h2 ⟨a', b', c', by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega⟩

lemma glue_up : (∀ k, ¬ Up (glue α β) k) ↔ (∀ k, ¬ Up α k) ∧ ∀ k, ¬ Up β k := by
  constructor
  · intro h
    refine ⟨fun k ⟨a, b, ha, hb, hab⟩ => h k ?_, fun k ⟨a, b, ha, hb, hab⟩ => h (i+2+k) ?_⟩
    · exact ⟨⟨a, by have := a.2; omega⟩, ⟨b, by have := b.2; omega⟩, ha, hb, by rw [glue1 α β _ b rfl, glue1 α β _ a rfl]; exact hab⟩
    · exact ⟨⟨i+2+a, by have := a.2; omega⟩, ⟨i+2+b, by have := b.2; omega⟩, by simp only; omega, by simp only; omega, by rw [glue4 α β _ b rfl, glue4 α β _ a rfl]; omega⟩
  · rintro ⟨h1, h2⟩ k ⟨a, b, ha, hb, hab⟩
    rcases glue_cases α β a with ⟨a', a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a', a1, a2⟩ <;>
    rcases glue_cases α β b with ⟨b', b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b', b1, b2⟩ <;>
    first
      | (exfalso; omega)
      | exact h1 a' ⟨a', b', rfl, by omega, by omega⟩
      | exact h2 a' ⟨a', b', rfl, by omega, by omega⟩

lemma glue_dn : (∀ k < i, ¬ Dn (glue α β) k) ↔ ∀ k, ¬ Dn α k := by
  constructor
  · rintro h k ⟨a, b, ha, hb, hab⟩
    exact h k (by have := a.2; omega) ⟨⟨a, by have := a.2; omega⟩, ⟨b, by have := b.2; omega⟩, ha, hb, by rw [glue1 α β _ a rfl, glue1 α β _ b rfl]; exact hab⟩
  · rintro h1 k hk ⟨a, b, ha, hb, hab⟩
    rcases glue_cases α β a with ⟨a', a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a', a1, a2⟩ <;>
    rcases glue_cases α β b with ⟨b', b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b', b1, b2⟩ <;>
    first
      | (exfalso; omega)
      | exact h1 a' ⟨a', b', rfl, by omega, by omega⟩

lemma glue_bond : Dn (glue α β) i := by
  refine ⟨⟨i, by omega⟩, ⟨i+1, by omega⟩, rfl, rfl, ?_⟩
  rw [glue2 α β _ rfl, glue3 α β _ rfl]
end Glue

lemma glue_surj {i j : ℕ} (σ : Perm (Fin (i+2+j))) (hav : Av321 σ) (hd : Dn σ i) : ∃ (α : Perm (Fin i)) (β : Perm (Fin j)), glue α β = σ := by
  obtain ⟨p, q, hp, hq, hpq⟩ := hd
  have low : ∀ a : Fin (i+2+j), (a:ℕ) < i → σ a < σ q := by
    intro a ha
    by_contra hc
    have h1 : σ a ≠ σ q := fun e => by have := congrArg Fin.val (σ.injective e); omega
    have h2 : σ a ≠ σ p := fun e => by have := congrArg Fin.val (σ.injective e); omega
    refine hav ⟨a, p, q, by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega, ?_⟩
    rw [Fin.lt_def] at hc ⊢; rw [ne_eq, Fin.ext_iff] at h1 h2; omega
  have high : ∀ a : Fin (i+2+j), i + 1 < (a:ℕ) → σ p < σ a := by
    intro a ha
    by_contra hc
    have h1 : σ a ≠ σ q := fun e => by have := congrArg Fin.val (σ.injective e); omega
    have h2 : σ a ≠ σ p := fun e => by have := congrArg Fin.val (σ.injective e); omega
    refine hav ⟨p, q, a, by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega, ?_, by rw [Fin.lt_def]; omega⟩
    rw [Fin.lt_def] at hc ⊢; rw [ne_eq, Fin.ext_iff] at h1 h2; omega
  have hv : (σ q : ℕ) = i := by
    have h1 : (univ.filter fun x : Fin (i+2+j) => σ x < σ q) = univ.filter fun x => x < p := by
      ext x; simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h
        by_contra hc
        rw [Fin.lt_def] at hc
        rcases Nat.lt_trichotomy (x:ℕ) (i+1) with h2 | h2 | h2
        · have : x = p := Fin.ext (by omega)
          rw [this, Fin.lt_def] at h; omega
        · have : x = q := Fin.ext (by omega)
          rw [this] at h; exact lt_irrefl _ h
        · have := high x h2; rw [Fin.lt_def] at this h; omega
      · intro h; exact low x (by rw [Fin.lt_def] at h; omega)
    have h2 := congrArg card h1
    have h3 : #(univ.filter fun x : Fin (i+2+j) => σ x < σ q) = #(univ.filter fun y : Fin (i+2+j) => y < σ q) := by
      refine card_bij (fun x _ => σ x) (fun x hx => by simpa using hx) (fun _ _ _ _ e => σ.injective e) (fun y hy => ⟨σ.symm y, by simpa using hy, by simp⟩)
    have h4 : ∀ z : Fin (i+2+j), #(univ.filter fun y : Fin (i+2+j) => y < z) = z := fun z => by
      have : (univ.filter fun y : Fin (i+2+j) => y < z) = Iio z := by ext; simp
      rw [this, Fin.card_Iio]
    rw [h3, h4, h4] at h2; omega
  let f : Fin i → Fin i := fun a => ⟨σ ⟨a, by have := a.2; omega⟩, by have := low ⟨a, by have := a.2; omega⟩ a.2; rw [Fin.lt_def] at this; omega⟩
  let g : Fin j → Fin j := fun a => ⟨σ ⟨i+2+a, by have := a.2; omega⟩ - (i+2), by
    have h1 := (σ ⟨i+2+a, by have := a.2; omega⟩).2; have := high ⟨i+2+a, by have := a.2; omega⟩ (by simp only; omega); rw [Fin.lt_def] at this; omega⟩
  have hf : Function.Injective f := fun a b h => by
    have h0 : (σ ⟨a, by have := a.2; omega⟩ : ℕ) = σ ⟨b, by have := b.2; omega⟩ := congrArg (fun z : Fin i => (z:ℕ)) h
    have h1 := congrArg Fin.val (σ.injective (Fin.ext h0)); exact Fin.ext h1
  have hg : Function.Injective g := fun a b h => by
    have h0 := congrArg Fin.val h
    have h1 := high ⟨i+2+a, by have := a.2; omega⟩ (by simp only; omega); have h2 := high ⟨i+2+b, by have := b.2; omega⟩ (by simp only; omega)
    rw [Fin.lt_def] at h1 h2
    simp only [g] at h0
    have h3 := congrArg Fin.val (σ.injective (Fin.ext (by omega : (σ ⟨i+2+a, by have := a.2; omega⟩ : ℕ) = σ ⟨i+2+b, by have := b.2; omega⟩)))
    exact Fin.ext (by simp only at h3; omega)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), Equiv.ext fun x => Fin.ext ?_⟩
  rcases glue_cases (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)) (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)) x with
    ⟨a, a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a, a1, a2⟩
  · rw [a2, Equiv.ofBijective_apply]; simp only [f]; congr 3; exact a1.symm
  · rw [a2, show x = p from Fin.ext (by omega)]; omega
  · rw [a2, show x = q from Fin.ext (by omega)]; omega
  · rw [a2, Equiv.ofBijective_apply]; simp only [g]
    have h1 := high x (by omega); rw [Fin.lt_def] at h1
    have : (⟨i+2+a, by have := a.2; omega⟩ : Fin (i+2+j)) = x := Fin.ext a1.symm
    rw [this]; omega

lemma cnt_glue (i j : ℕ) : cnt (i+2+j) (fun π => ((Av321 π ∧ ∀ k, ¬ Up π k) ∧ ∀ k < i, ¬ Dn π k) ∧ Dn π i) =
    cnt i (fun π => Av321 π ∧ ∀ k, ¬ Up π k ∧ ¬ Dn π k) * cnt j (fun π => Av321 π ∧ ∀ k, ¬ Up π k) := by
  classical
  unfold cnt
  rw [← card_product]; symm
  have key : ∀ (α : Perm (Fin i)) (β : Perm (Fin j)), (((Av321 (glue α β) ∧ ∀ k, ¬ Up (glue α β) k) ∧ ∀ k < i, ¬ Dn (glue α β) k) ∧ Dn (glue α β) i) ↔
      (Av321 α ∧ ∀ k, ¬ Up α k ∧ ¬ Dn α k) ∧ (Av321 β ∧ ∀ k, ¬ Up β k) := by
    intro α β
    rw [glue_av, glue_up, glue_dn, forall_and]
    have := glue_bond α β; tauto
  refine card_bij (fun x _ => glue x.1 x.2) (fun x hx => ?_) (fun x _ y _ e => Prod.ext (glue_inj e).1 (glue_inj e).2) (fun σ hσ => ?_)
  · simp only [mem_product, mem_filter, mem_univ, true_and] at hx ⊢; exact (key _ _).mpr hx
  · simp only [mem_filter, mem_univ, true_and] at hσ
    obtain ⟨α, β, rfl⟩ := glue_surj σ hσ.1.1.1 hσ.2
    exact ⟨(α, β), by simp only [mem_product, mem_filter, mem_univ, true_and]; exact (key _ _).mp hσ, rfl⟩

lemma cnt_first (P : Perm (Fin n) → Prop) (R : ℕ → Perm (Fin n) → Prop) (N : ℕ) :
    cnt n P = cnt n (fun π => P π ∧ ∀ k < N, ¬ R k π) + ∑ i ∈ range N, cnt n (fun π => (P π ∧ ∀ k < i, ¬ R k π) ∧ R i π) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, cnt_split (fun π => P π ∧ ∀ k < N, ¬ R k π) (R N), sum_range_succ]
    have : cnt n (fun π => P π ∧ ∀ k < N+1, ¬ R k π) = cnt n (fun π => (P π ∧ ∀ k < N, ¬ R k π) ∧ ¬ R N π) :=
      cnt_congr fun π => by rw [Nat.forall_lt_succ_right]; tauto
    rw [this]; ring

section Series3
open PowerSeries

/-- `K` for 321-avoiding king permutations -/
noncomputable def KK : ℚ⟦X⟧ := PowerSeries.mk fun n => (cnt n fun π => Av321 π ∧ King π : ℚ)

lemma split_series : (PowerSeries.mk fun n => (cnt n fun π => Av321 π ∧ ∀ k, ¬ Up π k : ℚ)) =
    KK + X^2 * (KK * PowerSeries.mk fun n => (cnt n fun π => Av321 π ∧ ∀ k, ¬ Up π k : ℚ)) := by
  ext n
  have h := cnt_first (fun π : Perm (Fin n) => Av321 π ∧ ∀ k, ¬ Up π k) (fun k π => Dn π k) n
  have h1 : cnt n (fun π => (Av321 π ∧ ∀ k, ¬ Up π k) ∧ ∀ k < n, ¬ Dn π k) = cnt n (fun π => Av321 π ∧ King π) := cnt_congr fun π => by
    rw [king_iff, forall_and, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h k hk => h k ?_ hk, fun h k _ => h k⟩
    obtain ⟨a, _, ha, _⟩ := hk; have := a.2; omega
  rw [h1] at h
  have zero : ∀ i, n < i + 2 → cnt n (fun π => ((Av321 π ∧ ∀ k, ¬ Up π k) ∧ ∀ k < i, ¬ Dn π k) ∧ Dn π i) = 0 := fun i hi =>
    cnt_false fun π ⟨_, _, b, _, hb, _⟩ => by have := b.2; omega
  rw [map_add, KK, coeff_mk, coeff_mk, h, coeff_X_pow_mul']
  push_cast; congr 1
  split_ifs with hn
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
    rw [Nat.add_sub_cancel, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_succ, sum_range_succ]
    rw [zero (m+1) (by omega)]
    rw [← sum_range_succ, ← sum_range_succ, Nat.cast_zero, add_zero]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    simp only [coeff_mk]
    obtain ⟨j, rfl⟩ : ∃ j, m = i + j := ⟨m - i, by omega⟩
    rw [show i + j + 2 = i + 2 + j by ring, cnt_glue, Nat.add_sub_cancel_left]; push_cast
    congr 2; exact cnt_congr fun π => by rw [king_iff]
  · exact sum_eq_zero fun i _ => by rw [zero i (by omega), Nat.cast_zero]

/-- the Catalan series at `I = x/(1+x)` -/
noncomputable def cI : ℚ⟦X⟧ := cc.subst (X * (1 + X)⁻¹ : ℚ⟦X⟧)

/-- **Theorem 1.** `K(x) (1 + x² c(I)) = c(I)`, where `I = x/(1+x)` and `c` is the Catalan series. -/
theorem king_321 : KK * (1 + X^2 * cI) = cI := by
  have h1 := inc_bonds (fun n π => Av321 π) fun n i τ => av_tw i τ
  have h2 : (PowerSeries.mk fun n => (cnt n (fun π => Av321 π) : ℚ)) = cc := by unfold cc; congr 1; funext n; rw [card_av]
  rw [h2] at h1
  have h3 := split_series
  rw [h1, show (cc.subst wI : ℚ⟦X⟧) = cI from rfl] at h3
  linear_combination -h3

/-- the same in closed form -/
theorem king_321' : KK = cI * (1 + X^2 * cI)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]; exact king_321

/-- `K` is a root of the stated quadratic -/
theorem king_321_quadratic : X * (1 + X + X^2 + X^3 + X^4) * KK^2 - (1 + X + 2 * X^2 + 2 * X^3) * KK + (1 + X) = 0 := by
  have h0 : HasSubst (X * (1 + X)⁻¹ : ℚ⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have h1 : cI = 1 + X * (1 + X)⁻¹ * (cI * cI) := by
    have : cc.subst (X * (1 + X)⁻¹ : ℚ⟦X⟧) = (1 + X * (cc * cc)).subst (X * (1 + X)⁻¹ : ℚ⟦X⟧) := congrArg (fun f : ℚ⟦X⟧ => f.subst (X * (1 + X)⁻¹ : ℚ⟦X⟧)) cc_eq
    rw [← coe_substAlgHom h0, map_add, map_mul, map_mul, map_one, coe_substAlgHom h0, subst_X h0] at this
    exact this
  have h2 : (1 + X) * cI = (1 + X) + X * (cI * cI) := by
    linear_combination (1 + X) * h1 + (X * (cI * cI)) * one_add_inv
  have h3 := king_321
  have h4 : cI * (1 - X^2 * KK) = KK := by linear_combination -h3
  linear_combination (-(1 - X^2*KK)^2) * h2 + ((1+X)*(1 - X^2*KK) - X * (cI * (1 - X^2*KK) + KK)) * h4

end Series3
end KingPerm
#print axioms KingPerm.king_321
#print axioms KingPerm.king_321'
#print axioms KingPerm.king_321_quadratic
#print axioms KingPerm.baxter_king
