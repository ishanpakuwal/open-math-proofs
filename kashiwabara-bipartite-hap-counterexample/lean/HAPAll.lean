import Mathlib
import Mathlib.Tactic.Sat.FromLRAT

/-!
# A counterexample to Kashiwabara's Conjecture 21 (complete bipartite graphs `K_{k,k}`)

Ten teams: the left teams `0,…,4` and the right teams `5,…,9`; every left team plays
every right team once (the graph `K_{5,5}`), one game per team per day, on five days.
The home-away table `P` below fixes on every day which five teams play at home; a game is
possible on a day only if one team is at home and the other away.

* `frac_feasible`: the linear relaxation (Briskorn's polytope `P(K_{5,5}, HA)`) has a point
  with all coordinates in `{0, 1/2, 1}`.
* `no_integral`: it has no integral point, i.e. no schedule exists.
-/

namespace HAP

open Finset

/-- Home (`true`) or away (`false`) for team `v` on day `d`. -/
def P : Fin 10 → Fin 5 → Bool :=
  ![![false, true, true, true, true], ![false, false, true, false, false],
    ![true, false, true, true, true], ![false, true, false, true, false],
    ![true, true, false, false, true], ![true, true, true, false, false],
    ![true, true, false, true, false], ![false, false, false, true, false],
    ![true, false, true, false, true], ![false, false, false, false, true]]

/-- Left team `i` and right team `j`. -/
def L (i : Fin 5) : Fin 10 := ⟨i.val, by omega⟩
def R (j : Fin 5) : Fin 10 := ⟨j.val + 5, by omega⟩

/-- Every day is an equal partition: five teams at home, five away. -/
theorem balanced : ∀ d : Fin 5, (univ.filter (fun v : Fin 10 => P v d = true)).card = 5 := by
  decide

/-- The game `L i` against `R j` may be played on day `d`. -/
def Plays (i j d : Fin 5) : Prop := P (L i) d ≠ P (R j) d

instance (i j d : Fin 5) : Decidable (Plays i j d) := by unfold Plays; infer_instance

/-! ## The fractional point -/

/-- Twice the fractional point. -/
def y : Fin 5 → Fin 5 → Fin 5 → ℕ :=
  ![![![1, 0, 0, 1, 0], ![0, 0, 0, 0, 2], ![0, 0, 2, 0, 0], ![1, 1, 0, 0, 0], ![0, 1, 0, 1, 0]],
    ![![1, 1, 0, 0, 0], ![0, 1, 1, 0, 0], ![0, 0, 0, 2, 0], ![1, 0, 0, 0, 1], ![0, 0, 1, 0, 1]],
    ![![0, 1, 0, 0, 1], ![0, 1, 1, 0, 0], ![1, 0, 0, 0, 1], ![0, 0, 0, 2, 0], ![1, 0, 1, 0, 0]],
    ![![0, 0, 1, 1, 0], ![2, 0, 0, 0, 0], ![0, 2, 0, 0, 0], ![0, 0, 1, 0, 1], ![0, 0, 0, 1, 1]],
    ![![0, 0, 1, 0, 1], ![0, 0, 0, 2, 0], ![1, 0, 0, 0, 1], ![0, 1, 1, 0, 0], ![1, 1, 0, 0, 0]]]

lemma y_zero : ∀ i j d, ¬ Plays i j d → y i j d = 0 := by decide
lemma y_game : ∀ i j, ∑ d, y i j d = 2 := by decide
lemma y_left : ∀ i d, ∑ j, y i j d = 2 := by decide
lemma y_right : ∀ j d, ∑ i, y i j d = 2 := by decide

/-- The fractional point `x = y / 2`. -/
def x (i j d : Fin 5) : ℚ := (y i j d : ℚ) / 2

theorem frac_feasible :
    (∀ i j d, 0 ≤ x i j d) ∧ (∀ i j d, ¬ Plays i j d → x i j d = 0) ∧
    (∀ i j, ∑ d, x i j d = 1) ∧ (∀ i d, ∑ j, x i j d = 1) ∧ (∀ j d, ∑ i, x i j d = 1) := by
  refine ⟨fun i j d => by unfold x; positivity, fun i j d h => by simp [x, y_zero i j d h],
    fun i j => ?_, fun i d => ?_, fun j d => ?_⟩
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_game]; norm_num
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_left]; norm_num
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_right]; norm_num

/-! ## No schedule -/

/-- All words of length 5 over `Fin 5`. -/
def words : List (List (Fin 5)) :=
  (List.finRange 5).flatMap fun a => (List.finRange 5).flatMap fun b =>
    (List.finRange 5).flatMap fun c => (List.finRange 5).flatMap fun e =>
      (List.finRange 5).map fun f => [a, b, c, e, f]

def rowOK (i : Fin 5) (l : List (Fin 5)) : Bool :=
  (List.finRange 5).all fun j => decide (Plays i j (l.getD j.val 0))

def compat (a b : List (Fin 5)) : Bool :=
  (List.finRange 5).all fun j => decide (a.getD j.val 0 ≠ b.getD j.val 0)

def cand (i : Fin 5) : List (List (Fin 5)) := words.filter (fun l => rowOK i l && decide l.Nodup)

def search : Bool :=
  (cand 0).all fun a => (cand 1).all fun b => !compat a b ||
    (cand 2).all fun c => !(compat a c && compat b c) ||
      (cand 3).all fun e => !(compat a e && compat b e && compat c e) ||
        (cand 4).all fun f => !(compat a f && compat b f && compat c f && compat e f)

theorem search_true : search = true := by decide +kernel

lemma getD_ofFn (f : Fin 5 → Fin 5) (j : Fin 5) : (List.ofFn f).getD j.val 0 = f j := by
  fin_cases j <;> rfl

lemma mem_cand (i : Fin 5) (f : Fin 5 → Fin 5) (hf : Function.Injective f)
    (hp : ∀ j, Plays i j (f j)) : List.ofFn f ∈ cand i := by
  unfold cand
  rw [List.mem_filter]
  refine ⟨?_, ?_⟩
  · have : List.ofFn f = [f 0, f 1, f 2, f 3, f 4] := by simp [List.ofFn_succ]
    rw [this]; simp [words]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.nodup_ofFn]
    refine ⟨?_, hf⟩
    simp only [rowOK, List.all_eq_true, decide_eq_true_eq, getD_ofFn]
    exact fun j _ => hp j

lemma compat_ofFn (f g : Fin 5 → Fin 5) (h : ∀ j, f j ≠ g j) :
    compat (List.ofFn f) (List.ofFn g) = true := by
  simp only [compat, List.all_eq_true, decide_eq_true_eq, getD_ofFn]
  exact fun j _ => h j

/-- No Latin-square schedule exists. -/
theorem no_latin : ¬ ∃ D : Fin 5 → Fin 5 → Fin 5, (∀ i j, Plays i j (D i j)) ∧
    (∀ i, Function.Injective (D i)) ∧ (∀ j, Function.Injective (fun i => D i j)) := by
  rintro ⟨D, hp, hr, hc⟩
  have hs := search_true
  have cd : ∀ i k, i ≠ k → ∀ j, D i j ≠ D k j := fun i k hik j h => hik (hc j h)
  have m : ∀ i, List.ofFn (D i) ∈ cand i := fun i => mem_cand i _ (hr i) (hp i)
  have c : ∀ i k, i ≠ k → compat (List.ofFn (D i)) (List.ofFn (D k)) = true :=
    fun i k h => compat_ofFn _ _ (cd i k h)
  simp only [search, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff] at hs
  have h1 := (hs _ (m 0) _ (m 1)).resolve_left (by rw [c 0 1 (by decide)]; decide)
  have h2 := (h1 _ (m 2)).resolve_left (by rw [c 0 2 (by decide), c 1 2 (by decide)]; decide)
  have h3 := (h2 _ (m 3)).resolve_left
    (by rw [c 0 3 (by decide), c 1 3 (by decide), c 2 3 (by decide)]; decide)
  have h4 := h3 _ (m 4)
  rw [c 0 4 (by decide), c 1 4 (by decide), c 2 4 (by decide), c 3 4 (by decide)] at h4
  revert h4; decide

lemma exists_one {f : Fin 5 → ℕ} (h : ∑ d, f d = 1) : ∃ d, f d = 1 := by
  by_contra hne
  push Not at hne
  have hle : ∀ d, f d ≤ 1 := fun d => h ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ d)
  have : ∀ d, f d = 0 := fun d => by have := hle d; have := hne d; omega
  simp [this] at h

lemma two_le {f : Fin 5 → ℕ} {a b : Fin 5} (hab : a ≠ b) (ha : f a = 1) (hb : f b = 1) :
    2 ≤ ∑ d, f d := by
  have : ∑ d ∈ ({a, b} : Finset (Fin 5)), f d ≤ ∑ d, f d :=
    Finset.sum_le_sum_of_subset (subset_univ _)
  rw [Finset.sum_pair hab, ha, hb] at this
  exact this

/-- **No integral point**: the home-away table admits no schedule of `K_{5,5}`. -/
theorem no_integral : ¬ ∃ z : Fin 5 → Fin 5 → Fin 5 → ℕ,
    (∀ i j d, ¬ Plays i j d → z i j d = 0) ∧ (∀ i j, ∑ d, z i j d = 1) ∧
    (∀ i d, ∑ j, z i j d = 1) ∧ (∀ j d, ∑ i, z i j d = 1) := by
  rintro ⟨z, h0, hg, hl, hr⟩
  choose D hD using fun i j => exists_one (hg i j)
  apply no_latin
  refine ⟨D, fun i j => ?_, fun i j j' h => ?_, fun j i i' h => ?_⟩
  · by_contra hn; have := h0 i j _ hn; rw [hD i j] at this; exact one_ne_zero this
  · by_contra hne
    have := two_le (f := fun j'' => z i j'' (D i j)) hne (hD i j) (by show z i j' (D i j) = 1; rw [h]; exact hD i j')
    rw [hl] at this; omega
  · by_contra hne
    simp only at h
    have := two_le (f := fun i'' => z i'' j (D i j)) hne (hD i j) (by show z i' j (D i j) = 1; rw [h]; exact hD i' j)
    rw [hr] at this; omega


/-! ## Every `K_{n,n}` with `n ≥ 10`

Pad the table: `m ≥ 5` new left teams, `m` new right teams and `m` new days.  On a new day
all ten old teams are at home, so no old pair can meet on a new day and the old 5 × 5 block
of any schedule would be a schedule of the old table. -/

section Pad

variable (m : ℕ) [NeZero m]

/-- Teams of one side, and days: five old ones and `m` new ones. -/
abbrev T := Fin 5 ⊕ Fin m

/-- Shift of a new index by an old one, inside `Fin m`. -/
def J (hm : 5 ≤ m) (j : Fin 5) : Fin m := ⟨j.val, by omega⟩

/-- Home bits of the left teams. -/
def PL : T m → T m → Bool
  | .inl i, .inl d => P (L i) d
  | .inl _, .inr _ => true
  | .inr _, .inl _ => true
  | .inr s, .inr e => decide (5 ≤ (e - s).val)

/-- Home bits of the right teams. -/
def PR : T m → T m → Bool
  | .inl j, .inl d => P (R j) d
  | .inl _, .inr _ => true
  | .inr _, _ => false

/-- Every day is an equal partition of the `2(5+m)` teams. -/
lemma card_val_lt (hm : 5 ≤ m) : (univ.filter fun u : Fin m => u.val < 5).card = 5 := by
  have : (univ.filter fun u : Fin m => u.val < 5) = univ.map (Fin.castLEEmb hm) := by
    ext u; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨u.val, h⟩, Fin.ext rfl⟩
    · rintro ⟨a, -, rfl⟩; simp [a.isLt]
  rw [this, card_map, card_univ, Fintype.card_fin]

lemma card_lt_five (e : Fin m) (hm : 5 ≤ m) :
    (univ.filter fun s : Fin m => (e - s).val < 5).card = 5 := by
  refine Eq.trans ?_ (card_val_lt m hm)
  apply Finset.card_bij (fun s _ => e - s)
  · intro s hs; simpa using hs
  · intro a _ b _ h; exact sub_right_injective h
  · intro u hu; exact ⟨e - u, by simpa using hu, by simp⟩

lemma card_ge_five (e : Fin m) (hm : 5 ≤ m) :
    (univ.filter fun s : Fin m => 5 ≤ (e - s).val).card = m - 5 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin m))) (fun s : Fin m => (e - s).val < 5)
  rw [card_lt_five m e hm, card_univ, Fintype.card_fin] at h
  have : (univ.filter fun s : Fin m => ¬ (e - s).val < 5)
      = (univ.filter fun s : Fin m => 5 ≤ (e - s).val) := by
    ext s; simp
  rw [this] at h; omega

/-- Every day is an equal partition: `5 + m` of the `2(5 + m)` teams are at home. -/
theorem pad_balanced (hm : 5 ≤ m) (d : T m) :
    (∑ v : T m, if PL m v d then 1 else 0) + (∑ v : T m, if PR m v d then 1 else 0) = 5 + m := by
  rcases d with d | e
  · have h1 : (∑ i : Fin 5, if PL m (.inl i) (.inl d) then 1 else 0) +
        (∑ j : Fin 5, if PR m (.inl j) (.inl d) then 1 else 0) = 5 := by
      fin_cases d <;> rfl
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [PL, PR, if_true, Bool.false_eq_true, if_false, sum_const_zero, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_zero] at h1 ⊢
    omega
  · simp only [Fintype.sum_sum_type, PL, PR, if_true, Bool.false_eq_true, if_false,
      sum_const_zero, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_zero,
      decide_eq_true_eq]
    rw [← Finset.card_filter, card_ge_five m e hm]
    omega

/-- The game of left team `a` and right team `b` may be played on day `d`. -/
def PlaysP (a b d : T m) : Prop := PL m a d ≠ PR m b d

/-- The fractional point of the padded table. -/
noncomputable def xp (hm : 5 ≤ m) : T m → T m → T m → ℚ
  | .inl i, .inl j, .inl d => x i j d
  | .inl _, .inl _, .inr _ => 0
  | .inl _, .inr _, .inl _ => 0
  | .inl _, .inr _, .inr _ => 1 / m
  | .inr _, .inl _, .inl _ => 0
  | .inr s, .inl j, .inr e => if e = s + J m hm j then 1 else 0
  | .inr _, .inr _, .inl _ => 1 / m
  | .inr s, .inr _, .inr e => if 5 ≤ (e - s).val then 1 / m else 0

lemma sum_ind_ge (hm : 5 ≤ m) (e : Fin m) :
    (∑ s : Fin m, if 5 ≤ (e - s).val then (1 / m : ℚ) else 0) = (m - 5) / m := by
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, card_ge_five m e hm, nsmul_eq_mul,
    Nat.cast_sub hm]
  ring

lemma sum_ind_ge' (hm : 5 ≤ m) (s : Fin m) :
    (∑ e : Fin m, if 5 ≤ (e - s).val then (1 / m : ℚ) else 0) = (m - 5) / m := by
  have h1 : (univ.filter fun e : Fin m => (e - s).val < 5).card = 5 := by
    have : (univ.filter fun e : Fin m => (e - s).val < 5).card
        = (univ.filter fun u : Fin m => u.val < 5).card := by
      apply Finset.card_bij (fun e _ => e - s)
      · intro e he; simpa using he
      · intro a _ b _ h; exact sub_left_injective h
      · intro u hu; exact ⟨u + s, by simpa using hu, by simp⟩
    rw [this, card_val_lt m hm]
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin m))) (fun e : Fin m => (e - s).val < 5)
  rw [h1, card_univ, Fintype.card_fin] at h
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have : (univ.filter fun e : Fin m => 5 ≤ (e - s).val).card = m - 5 := by
    have e2 : (univ.filter fun e : Fin m => ¬ (e - s).val < 5)
        = (univ.filter fun e : Fin m => 5 ≤ (e - s).val) := by ext; simp
    rw [e2] at h; omega
  rw [this, Nat.cast_sub hm]; ring

lemma J_val (hm : 5 ≤ m) (j : Fin 5) : (J m hm j).val = j.val := rfl

lemma eq_add_J_iff (hm : 5 ≤ m) (s e : Fin m) (j : Fin 5) :
    e = s + J m hm j ↔ (e - s).val = j.val := by
  rw [← J_val m hm j, ← Fin.ext_iff]
  constructor
  · intro h; rw [h]; simp
  · intro h; rw [← h]; simp

lemma sum_J (hm : 5 ≤ m) (s e : Fin m) :
    (∑ j : Fin 5, if e = s + J m hm j then (1 : ℚ) else 0) = if (e - s).val < 5 then 1 else 0 := by
  simp only [eq_add_J_iff]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨(e - s).val, h⟩ : Fin 5)]
    · simp
    · intro j _ hj; rw [if_neg]; intro h'; apply hj; exact Fin.ext h'.symm
    · simp
  · apply Finset.sum_eq_zero; intro j _; rw [if_neg]; intro h'; exact h (h' ▸ j.isLt)

theorem pad_frac (hm : 5 ≤ m) :
    (∀ a b d, 0 ≤ xp m hm a b d) ∧ (∀ a b d, ¬ PlaysP m a b d → xp m hm a b d = 0) ∧
    (∀ a b, ∑ d, xp m hm a b d = 1) ∧ (∀ a d, ∑ b, xp m hm a b d = 1) ∧
    (∀ b d, ∑ a, xp m hm a b d = 1) := by
  have hm0 : (m : ℚ) ≠ 0 := by have : 0 < m := by omega
                               exact_mod_cast this.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (i|s) (j|t) (d|e) <;> simp only [xp] <;> (try split_ifs) <;> (try positivity)
    exact frac_feasible.1 i j d
  · rintro (i|s) (j|t) (d|e) h <;> simp only [xp, PlaysP, PL, PR, ne_eq, not_not] at h ⊢
    · exact frac_feasible.2.1 i j d (by simp [Plays, h])
    · simp at h
    · split_ifs with h2
      · exfalso; rw [h2] at h; simp only [add_sub_cancel_left, J_val, decide_eq_true_eq] at h; omega
      · rfl
    · simp at h
    · split_ifs with h2
      · simp [h2] at h
      · rfl
  · rintro (i|s) (j|t)
    · simp only [Fintype.sum_sum_type, xp, sum_const_zero, add_zero]; exact frac_feasible.2.2.1 i j
    · simp only [Fintype.sum_sum_type, xp, sum_const_zero, zero_add, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]; field_simp
    · simp only [Fintype.sum_sum_type, xp, sum_const_zero, zero_add]
      rw [Finset.sum_ite_eq' univ (s + J m hm j)]; simp
    · simp only [Fintype.sum_sum_type, xp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [sum_ind_ge' m hm s]; field_simp; push_cast [Nat.cast_ofNat]; ring
  · rintro (i|s) (d|e)
    · simp only [Fintype.sum_sum_type, xp, sum_const_zero, add_zero]; exact frac_feasible.2.2.2.1 i d
    · simp only [Fintype.sum_sum_type, xp, sum_const_zero, zero_add, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]; field_simp
    · simp only [Fintype.sum_sum_type, xp, sum_const_zero, zero_add, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]; field_simp
    · simp only [Fintype.sum_sum_type, xp]
      rw [sum_J m hm s e, Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      split_ifs with h
      · simp [show ¬ 5 ≤ (e - s).val by omega]
      · simp [show 5 ≤ (e - s).val by omega, hm0]
  · rintro (j|t) (d|e)
    · simp only [Fintype.sum_sum_type, xp, sum_const_zero, add_zero]; exact frac_feasible.2.2.2.2 j d
    · simp only [Fintype.sum_sum_type, xp, sum_const_zero, zero_add]
      rw [Finset.sum_eq_single (e - J m hm j)]
      · simp
      · intro s _ hs; rw [if_neg]; intro h; apply hs; rw [h]; simp
      · simp
    · simp only [Fintype.sum_sum_type, xp, sum_const_zero, zero_add, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]; field_simp
    · simp only [Fintype.sum_sum_type, xp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [sum_ind_ge m hm e]; field_simp; push_cast [Nat.cast_ofNat]; ring

lemma exists_one' {α : Type*} [Fintype α] {f : α → ℕ} (h : ∑ d, f d = 1) : ∃ d, f d = 1 := by
  by_contra hne
  push Not at hne
  have hle : ∀ d, f d ≤ 1 := fun d => h ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ d)
  have : ∀ d, f d = 0 := fun d => by have := hle d; have := hne d; omega
  simp [this] at h

lemma two_le' {α : Type*} [Fintype α] [DecidableEq α] {f : α → ℕ} {a b : α} (hab : a ≠ b)
    (ha : f a = 1) (hb : f b = 1) : 2 ≤ ∑ d, f d := by
  have : ∑ d ∈ ({a, b} : Finset α), f d ≤ ∑ d, f d :=
    Finset.sum_le_sum_of_subset (subset_univ _)
  rw [Finset.sum_pair hab, ha, hb] at this
  exact this

/-- **No schedule for the padded table.** -/
theorem pad_no_integral : ¬ ∃ z : T m → T m → T m → ℕ,
    (∀ a b d, ¬ PlaysP m a b d → z a b d = 0) ∧ (∀ a b, ∑ d, z a b d = 1) ∧
    (∀ a d, ∑ b, z a b d = 1) ∧ (∀ b d, ∑ a, z a b d = 1) := by
  rintro ⟨z, h0, hg, hl, hr⟩
  choose D hD using fun a b => exists_one' (hg a b)
  have hpl : ∀ a b, PlaysP m a b (D a b) := fun a b => by
    by_contra hn; have := h0 a b _ hn; rw [hD a b] at this; exact one_ne_zero this
  have old : ∀ i j, ∃ d : Fin 5, D (.inl i) (.inl j) = .inl d := by
    intro i j
    rcases hD' : D (.inl i) (.inl j) with d | e
    · exact ⟨d, rfl⟩
    · have := hpl (.inl i) (.inl j); rw [hD'] at this; simp [PlaysP, PL, PR] at this
  choose E hE using old
  apply no_latin
  refine ⟨E, fun i j => ?_, fun i j j' h => ?_, fun j i i' h => ?_⟩
  · have := hpl (.inl i) (.inl j); rw [hE] at this; exact this
  · by_contra hne
    have hne' : (Sum.inl j : T m) ≠ Sum.inl j' := fun h' => hne (Sum.inl_injective h')
    have := two_le' (f := fun b => z (.inl i) b (D (.inl i) (.inl j))) hne' (hD _ _)
      (by show z (.inl i) (.inl j') (D (.inl i) (.inl j)) = 1
          rw [hE, h, ← hE]; exact hD _ _)
    rw [hl] at this; omega
  · by_contra hne
    simp only at h
    have hne' : (Sum.inl i : T m) ≠ Sum.inl i' := fun h' => hne (Sum.inl_injective h')
    have := two_le' (f := fun a => z a (.inl j) (D (.inl i) (.inl j))) hne' (hD _ _)
      (by show z (.inl i') (.inl j) (D (.inl i) (.inl j)) = 1
          rw [hE, h, ← hE]; exact hD _ _)
    rw [hr] at this; omega

end Pad
end HAP



/-!
# A home-away table for `K_{6,6}` with a fractional schedule but no schedule

**AI-assisted proof (Claude)**

Same statements as `HAPBipartite.lean`, for 6 teams on each side.
-/

namespace HAP6

open Finset

def P : Fin 12 → Fin 6 → Bool :=
  ![![false, true, true, true, true, false],
    ![false, false, true, false, false, true],
    ![true, false, true, true, true, false],
    ![false, true, false, true, false, true],
    ![true, true, false, false, true, true],
    ![true, false, true, false, true, false],
    ![true, true, true, false, false, false],
    ![true, true, false, true, false, true],
    ![false, false, false, true, false, false],
    ![true, false, true, false, true, true],
    ![false, false, false, false, true, true],
    ![false, true, false, true, false, false]]

def L (i : Fin 6) : Fin 12 := ⟨i.val, by omega⟩
def R (j : Fin 6) : Fin 12 := ⟨j.val + 6, by omega⟩

theorem balanced : ∀ d : Fin 6, (univ.filter (fun v : Fin 12 => P v d = true)).card = 6 := by
  decide

def Plays (i j d : Fin 6) : Prop := P (L i) d ≠ P (R j) d

instance (i j d : Fin 6) : Decidable (Plays i j d) := by unfold Plays; infer_instance

/-- `2` times the fractional point. -/
def y : Fin 6 → Fin 6 → Fin 6 → ℕ :=
  ![![![1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 2], ![0, 0, 1, 0, 1, 0], ![1, 1, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![0, 0, 1, 0, 1, 0]],
    ![![1, 0, 0, 0, 0, 1], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 1], ![1, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 1, 0], ![0, 2, 0, 0, 0, 0]],
    ![![0, 1, 0, 0, 1, 0], ![0, 1, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 0], ![0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 2], ![1, 0, 1, 0, 0, 0]],
    ![![0, 0, 1, 1, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0], ![0, 0, 1, 0, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 0, 2]],
    ![![0, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 0, 1], ![0, 1, 1, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0]],
    ![![0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 1, 0], ![1, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 2], ![1, 0, 1, 0, 0, 0], ![0, 0, 0, 2, 0, 0]]]

lemma y_zero : ∀ i j d, ¬ Plays i j d → y i j d = 0 := by decide +kernel
lemma y_game : ∀ i j, ∑ d, y i j d = 2 := by decide +kernel
lemma y_left : ∀ i d, ∑ j, y i j d = 2 := by decide +kernel
lemma y_right : ∀ j d, ∑ i, y i j d = 2 := by decide +kernel

def x (i j d : Fin 6) : ℚ := (y i j d : ℚ) / 2

theorem frac_feasible :
    (∀ i j d, 0 ≤ x i j d) ∧ (∀ i j d, ¬ Plays i j d → x i j d = 0) ∧
    (∀ i j, ∑ d, x i j d = 1) ∧ (∀ i d, ∑ j, x i j d = 1) ∧ (∀ j d, ∑ i, x i j d = 1) := by
  refine ⟨fun i j d => by unfold x; positivity, fun i j d h => by simp [x, y_zero i j d h],
    fun i j => ?_, fun i d => ?_, fun j d => ?_⟩
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_game]; norm_num
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_left]; norm_num
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_right]; norm_num

/-- Rows of a schedule for left team `i`: injective, allowed days. -/
def cand (i : Fin 6) : List (List (Fin 6)) :=
  (List.finRange 6).flatMap fun a0 => if decide (Plays i 0 a0) then
    (List.finRange 6).flatMap fun a1 => if decide (Plays i 1 a1) && decide (a0 ≠ a1) then
    (List.finRange 6).flatMap fun a2 => if decide (Plays i 2 a2) && decide (a0 ≠ a2) && decide (a1 ≠ a2) then
    (List.finRange 6).flatMap fun a3 => if decide (Plays i 3 a3) && decide (a0 ≠ a3) && decide (a1 ≠ a3) && decide (a2 ≠ a3) then
    (List.finRange 6).flatMap fun a4 => if decide (Plays i 4 a4) && decide (a0 ≠ a4) && decide (a1 ≠ a4) && decide (a2 ≠ a4) && decide (a3 ≠ a4) then
    (List.finRange 6).flatMap fun a5 => if decide (Plays i 5 a5) && decide (a0 ≠ a5) && decide (a1 ≠ a5) && decide (a2 ≠ a5) && decide (a3 ≠ a5) && decide (a4 ≠ a5) then
    [[a0, a1, a2, a3, a4, a5]] else [] else [] else [] else [] else [] else []

def compat (a b : List (Fin 6)) : Bool :=
  (List.finRange 6).all fun j => decide (a.getD j.val 0 ≠ b.getD j.val 0)

def search : Bool :=
  (cand 3).all fun r3 =>
    (cand 4).all fun r4 => !(compat r3 r4) ||
    (cand 1).all fun r1 => !(compat r3 r1 && compat r4 r1) ||
    (cand 5).all fun r5 => !(compat r3 r5 && compat r4 r5 && compat r1 r5) ||
    (cand 0).all fun r0 => !(compat r3 r0 && compat r4 r0 && compat r1 r0 && compat r5 r0) ||
    (cand 2).all fun r2 => !(compat r3 r2 && compat r4 r2 && compat r1 r2 && compat r5 r2 && compat r0 r2)

theorem search_true : search = true := by decide +kernel

lemma getD_ofFn (f : Fin 6 → Fin 6) (j : Fin 6) : (List.ofFn f).getD j.val 0 = f j := by
  fin_cases j <;> rfl

lemma mem_cand (i : Fin 6) (f : Fin 6 → Fin 6) (hf : Function.Injective f)
    (hp : ∀ j, Plays i j (f j)) : List.ofFn f ∈ cand i := by
  have : List.ofFn f = [f 0, f 1, f 2, f 3, f 4, f 5] := by simp [List.ofFn_succ]
  rw [this]
  simp [cand, List.mem_flatMap, hp, hf.ne_iff]

lemma compat_ofFn (f g : Fin 6 → Fin 6) (h : ∀ j, f j ≠ g j) :
    compat (List.ofFn f) (List.ofFn g) = true := by
  simp only [compat, List.all_eq_true, decide_eq_true_eq, getD_ofFn]
  exact fun j _ => h j

theorem no_latin : ¬ ∃ D : Fin 6 → Fin 6 → Fin 6, (∀ i j, Plays i j (D i j)) ∧
    (∀ i, Function.Injective (D i)) ∧ (∀ j, Function.Injective (fun i => D i j)) := by
  rintro ⟨D, hp, hr, hc⟩
  have hs := search_true
  have cd : ∀ i k, i ≠ k → ∀ j, D i j ≠ D k j := fun i k hik j h => hik (hc j h)
  have m : ∀ i, List.ofFn (D i) ∈ cand i := fun i => mem_cand i _ (hr i) (hp i)
  have c : ∀ i k, i ≠ k → compat (List.ofFn (D i)) (List.ofFn (D k)) = true :=
    fun i k h => compat_ofFn _ _ (cd i k h)
  simp only [search, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff] at hs
  have h1 := (hs _ (m 3) _ (m 4)).resolve_left (by rw [c 3 4 (by decide)]; decide)
  have h2 := (h1 _ (m 1)).resolve_left (by rw [c 3 1 (by decide), c 4 1 (by decide)]; decide)
  have h3 := (h2 _ (m 5)).resolve_left (by rw [c 3 5 (by decide), c 4 5 (by decide), c 1 5 (by decide)]; decide)
  have h4 := (h3 _ (m 0)).resolve_left (by rw [c 3 0 (by decide), c 4 0 (by decide), c 1 0 (by decide), c 5 0 (by decide)]; decide)
  have hl := h4 _ (m 2)
  rw [c 3 2 (by decide), c 4 2 (by decide), c 1 2 (by decide), c 5 2 (by decide), c 0 2 (by decide)] at hl
  revert hl; decide

lemma exists_one {f : Fin 6 → ℕ} (h : ∑ d, f d = 1) : ∃ d, f d = 1 := by
  by_contra hne
  push Not at hne
  have hle : ∀ d, f d ≤ 1 := fun d => h ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ d)
  have : ∀ d, f d = 0 := fun d => by have := hle d; have := hne d; omega
  simp [this] at h

lemma two_le {f : Fin 6 → ℕ} {a b : Fin 6} (hab : a ≠ b) (ha : f a = 1) (hb : f b = 1) :
    2 ≤ ∑ d, f d := by
  have : ∑ d ∈ ({a, b} : Finset (Fin 6)), f d ≤ ∑ d, f d :=
    Finset.sum_le_sum_of_subset (subset_univ _)
  rw [Finset.sum_pair hab, ha, hb] at this
  exact this

/-- **No integral point**: the home-away table admits no schedule of `K_{6,6}`. -/
theorem no_integral : ¬ ∃ z : Fin 6 → Fin 6 → Fin 6 → ℕ,
    (∀ i j d, ¬ Plays i j d → z i j d = 0) ∧ (∀ i j, ∑ d, z i j d = 1) ∧
    (∀ i d, ∑ j, z i j d = 1) ∧ (∀ j d, ∑ i, z i j d = 1) := by
  rintro ⟨z, h0, hg, hl, hr⟩
  choose D hD using fun i j => exists_one (hg i j)
  apply no_latin
  refine ⟨D, fun i j => ?_, fun i j j' h => ?_, fun j i i' h => ?_⟩
  · by_contra hn; have := h0 i j _ hn; rw [hD i j] at this; exact one_ne_zero this
  · by_contra hne
    have := two_le (f := fun j'' => z i j'' (D i j)) hne (hD i j) (by show z i j' (D i j) = 1; rw [h]; exact hD i j')
    rw [hl] at this; omega
  · by_contra hne
    simp only at h
    have := two_le (f := fun i'' => z i'' j (D i j)) hne (hD i j) (by show z i' j (D i j) = 1; rw [h]; exact hD i' j)
    rw [hr] at this; omega

end HAP6



/-!
# A home-away table for `K_{7,7}` with a fractional schedule but no schedule

**AI-assisted proof (Claude)**

Same statements as `HAPBipartite.lean`, for 7 teams on each side.
-/

namespace HAP7

open Finset

def P : Fin 14 → Fin 7 → Bool :=
  ![![false, true, true, true, true, false, false],
    ![false, false, true, false, false, true, false],
    ![true, false, true, true, true, false, false],
    ![false, true, false, true, false, true, false],
    ![true, true, false, false, true, true, false],
    ![true, false, true, false, true, false, true],
    ![true, false, true, false, true, true, true],
    ![true, true, true, false, false, false, true],
    ![true, true, false, true, false, true, true],
    ![false, false, false, true, false, false, false],
    ![true, false, true, false, true, true, false],
    ![false, false, false, false, true, true, true],
    ![false, true, false, true, false, false, true],
    ![false, true, false, true, false, false, true]]

def L (i : Fin 7) : Fin 14 := ⟨i.val, by omega⟩
def R (j : Fin 7) : Fin 14 := ⟨j.val + 7, by omega⟩

theorem balanced : ∀ d : Fin 7, (univ.filter (fun v : Fin 14 => P v d = true)).card = 7 := by
  decide

def Plays (i j d : Fin 7) : Prop := P (L i) d ≠ P (R j) d

instance (i j d : Fin 7) : Decidable (Plays i j d) := by unfold Plays; infer_instance

/-- `14` times the fractional point. -/
def y : Fin 7 → Fin 7 → Fin 7 → ℕ :=
  ![![![7, 0, 0, 7, 0, 0, 0], ![0, 0, 0, 0, 0, 14, 0], ![0, 0, 7, 0, 7, 0, 0], ![7, 7, 0, 0, 0, 0, 0], ![0, 7, 0, 7, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 14], ![0, 0, 7, 0, 7, 0, 0]],
    ![![7, 0, 0, 0, 0, 4, 3], ![0, 10, 0, 0, 0, 0, 4], ![0, 0, 2, 12, 0, 0, 0], ![7, 0, 0, 0, 7, 0, 0], ![0, 0, 0, 0, 7, 0, 7], ![0, 4, 10, 0, 0, 0, 0], ![0, 0, 2, 2, 0, 10, 0]],
    ![![0, 4, 0, 0, 0, 0, 10], ![0, 0, 9, 0, 1, 0, 4], ![9, 0, 5, 0, 0, 0, 0], ![0, 0, 0, 14, 0, 0, 0], ![0, 0, 0, 0, 0, 14, 0], ![5, 0, 0, 0, 9, 0, 0], ![0, 10, 0, 0, 4, 0, 0]],
    ![![0, 0, 7, 7, 0, 0, 0], ![14, 0, 0, 0, 0, 0, 0], ![0, 14, 0, 0, 0, 0, 0], ![0, 0, 7, 0, 7, 0, 0], ![0, 0, 0, 7, 7, 0, 0], ![0, 0, 0, 0, 0, 14, 0], ![0, 0, 0, 0, 0, 0, 14]],
    ![![0, 0, 7, 0, 6, 0, 1], ![0, 0, 0, 8, 0, 0, 6], ![0, 0, 0, 2, 0, 12, 0], ![0, 7, 7, 0, 0, 0, 0], ![0, 7, 0, 0, 0, 0, 7], ![5, 0, 0, 4, 5, 0, 0], ![9, 0, 0, 0, 3, 2, 0]],
    ![![0, 6, 0, 0, 8, 0, 0], ![0, 4, 0, 4, 6, 0, 0], ![0, 0, 0, 0, 0, 0, 14], ![0, 0, 0, 0, 0, 14, 0], ![9, 0, 5, 0, 0, 0, 0], ![0, 0, 4, 10, 0, 0, 0], ![5, 4, 5, 0, 0, 0, 0]],
    ![![0, 4, 0, 0, 0, 10, 0], ![0, 0, 5, 2, 7, 0, 0], ![5, 0, 0, 0, 7, 2, 0], ![0, 0, 0, 0, 0, 0, 14], ![5, 0, 9, 0, 0, 0, 0], ![4, 10, 0, 0, 0, 0, 0], ![0, 0, 0, 12, 0, 2, 0]]]

lemma y_zero : ∀ i j d, ¬ Plays i j d → y i j d = 0 := by decide +kernel
lemma y_game : ∀ i j, ∑ d, y i j d = 14 := by decide +kernel
lemma y_left : ∀ i d, ∑ j, y i j d = 14 := by decide +kernel
lemma y_right : ∀ j d, ∑ i, y i j d = 14 := by decide +kernel

def x (i j d : Fin 7) : ℚ := (y i j d : ℚ) / 14

theorem frac_feasible :
    (∀ i j d, 0 ≤ x i j d) ∧ (∀ i j d, ¬ Plays i j d → x i j d = 0) ∧
    (∀ i j, ∑ d, x i j d = 1) ∧ (∀ i d, ∑ j, x i j d = 1) ∧ (∀ j d, ∑ i, x i j d = 1) := by
  refine ⟨fun i j d => by unfold x; positivity, fun i j d h => by simp [x, y_zero i j d h],
    fun i j => ?_, fun i d => ?_, fun j d => ?_⟩
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_game]; norm_num
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_left]; norm_num
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_right]; norm_num

/-- Rows of a schedule for left team `i`: injective, allowed days. -/
def cand (i : Fin 7) : List (List (Fin 7)) :=
  (List.finRange 7).flatMap fun a0 => if decide (Plays i 0 a0) then
    (List.finRange 7).flatMap fun a1 => if decide (Plays i 1 a1) && decide (a0 ≠ a1) then
    (List.finRange 7).flatMap fun a2 => if decide (Plays i 2 a2) && decide (a0 ≠ a2) && decide (a1 ≠ a2) then
    (List.finRange 7).flatMap fun a3 => if decide (Plays i 3 a3) && decide (a0 ≠ a3) && decide (a1 ≠ a3) && decide (a2 ≠ a3) then
    (List.finRange 7).flatMap fun a4 => if decide (Plays i 4 a4) && decide (a0 ≠ a4) && decide (a1 ≠ a4) && decide (a2 ≠ a4) && decide (a3 ≠ a4) then
    (List.finRange 7).flatMap fun a5 => if decide (Plays i 5 a5) && decide (a0 ≠ a5) && decide (a1 ≠ a5) && decide (a2 ≠ a5) && decide (a3 ≠ a5) && decide (a4 ≠ a5) then
    (List.finRange 7).flatMap fun a6 => if decide (Plays i 6 a6) && decide (a0 ≠ a6) && decide (a1 ≠ a6) && decide (a2 ≠ a6) && decide (a3 ≠ a6) && decide (a4 ≠ a6) && decide (a5 ≠ a6) then
    [[a0, a1, a2, a3, a4, a5, a6]] else [] else [] else [] else [] else [] else [] else []

def compat (a b : List (Fin 7)) : Bool :=
  (List.finRange 7).all fun j => decide (a.getD j.val 0 ≠ b.getD j.val 0)

def search : Bool :=
  (cand 3).all fun r3 =>
    (cand 0).all fun r0 => !(compat r3 r0) ||
    (cand 5).all fun r5 => !(compat r3 r5 && compat r0 r5) ||
    (cand 4).all fun r4 => !(compat r3 r4 && compat r0 r4 && compat r5 r4) ||
    (cand 1).all fun r1 => !(compat r3 r1 && compat r0 r1 && compat r5 r1 && compat r4 r1) ||
    (cand 6).all fun r6 => !(compat r3 r6 && compat r0 r6 && compat r5 r6 && compat r4 r6 && compat r1 r6) ||
    (cand 2).all fun r2 => !(compat r3 r2 && compat r0 r2 && compat r5 r2 && compat r4 r2 && compat r1 r2 && compat r6 r2)

theorem search_true : search = true := by decide +kernel

lemma getD_ofFn (f : Fin 7 → Fin 7) (j : Fin 7) : (List.ofFn f).getD j.val 0 = f j := by
  fin_cases j <;> rfl

lemma mem_cand (i : Fin 7) (f : Fin 7 → Fin 7) (hf : Function.Injective f)
    (hp : ∀ j, Plays i j (f j)) : List.ofFn f ∈ cand i := by
  have : List.ofFn f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6] := by simp [List.ofFn_succ]
  rw [this]
  simp [cand, List.mem_flatMap, hp, hf.ne_iff]

lemma compat_ofFn (f g : Fin 7 → Fin 7) (h : ∀ j, f j ≠ g j) :
    compat (List.ofFn f) (List.ofFn g) = true := by
  simp only [compat, List.all_eq_true, decide_eq_true_eq, getD_ofFn]
  exact fun j _ => h j

theorem no_latin : ¬ ∃ D : Fin 7 → Fin 7 → Fin 7, (∀ i j, Plays i j (D i j)) ∧
    (∀ i, Function.Injective (D i)) ∧ (∀ j, Function.Injective (fun i => D i j)) := by
  rintro ⟨D, hp, hr, hc⟩
  have hs := search_true
  have cd : ∀ i k, i ≠ k → ∀ j, D i j ≠ D k j := fun i k hik j h => hik (hc j h)
  have m : ∀ i, List.ofFn (D i) ∈ cand i := fun i => mem_cand i _ (hr i) (hp i)
  have c : ∀ i k, i ≠ k → compat (List.ofFn (D i)) (List.ofFn (D k)) = true :=
    fun i k h => compat_ofFn _ _ (cd i k h)
  simp only [search, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff] at hs
  have h1 := (hs _ (m 3) _ (m 0)).resolve_left (by rw [c 3 0 (by decide)]; decide)
  have h2 := (h1 _ (m 5)).resolve_left (by rw [c 3 5 (by decide), c 0 5 (by decide)]; decide)
  have h3 := (h2 _ (m 4)).resolve_left (by rw [c 3 4 (by decide), c 0 4 (by decide), c 5 4 (by decide)]; decide)
  have h4 := (h3 _ (m 1)).resolve_left (by rw [c 3 1 (by decide), c 0 1 (by decide), c 5 1 (by decide), c 4 1 (by decide)]; decide)
  have h5 := (h4 _ (m 6)).resolve_left (by rw [c 3 6 (by decide), c 0 6 (by decide), c 5 6 (by decide), c 4 6 (by decide), c 1 6 (by decide)]; decide)
  have hl := h5 _ (m 2)
  rw [c 3 2 (by decide), c 0 2 (by decide), c 5 2 (by decide), c 4 2 (by decide), c 1 2 (by decide), c 6 2 (by decide)] at hl
  revert hl; decide

lemma exists_one {f : Fin 7 → ℕ} (h : ∑ d, f d = 1) : ∃ d, f d = 1 := by
  by_contra hne
  push Not at hne
  have hle : ∀ d, f d ≤ 1 := fun d => h ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ d)
  have : ∀ d, f d = 0 := fun d => by have := hle d; have := hne d; omega
  simp [this] at h

lemma two_le {f : Fin 7 → ℕ} {a b : Fin 7} (hab : a ≠ b) (ha : f a = 1) (hb : f b = 1) :
    2 ≤ ∑ d, f d := by
  have : ∑ d ∈ ({a, b} : Finset (Fin 7)), f d ≤ ∑ d, f d :=
    Finset.sum_le_sum_of_subset (subset_univ _)
  rw [Finset.sum_pair hab, ha, hb] at this
  exact this

/-- **No integral point**: the home-away table admits no schedule of `K_{7,7}`. -/
theorem no_integral : ¬ ∃ z : Fin 7 → Fin 7 → Fin 7 → ℕ,
    (∀ i j d, ¬ Plays i j d → z i j d = 0) ∧ (∀ i j, ∑ d, z i j d = 1) ∧
    (∀ i d, ∑ j, z i j d = 1) ∧ (∀ j d, ∑ i, z i j d = 1) := by
  rintro ⟨z, h0, hg, hl, hr⟩
  choose D hD using fun i j => exists_one (hg i j)
  apply no_latin
  refine ⟨D, fun i j => ?_, fun i j j' h => ?_, fun j i i' h => ?_⟩
  · by_contra hn; have := h0 i j _ hn; rw [hD i j] at this; exact one_ne_zero this
  · by_contra hne
    have := two_le (f := fun j'' => z i j'' (D i j)) hne (hD i j) (by show z i j' (D i j) = 1; rw [h]; exact hD i j')
    rw [hl] at this; omega
  · by_contra hne
    simp only at h
    have := two_le (f := fun i'' => z i'' j (D i j)) hne (hD i j) (by show z i' j (D i j) = 1; rw [h]; exact hD i' j)
    rw [hr] at this; omega

end HAP7



/-!
# A home-away table for `K_{8,8}` with a fractional schedule but no schedule

**AI-assisted proof (Claude)**

Same statements as `HAPBipartite.lean`, for 8 teams on each side.
-/

namespace HAP8

open Finset

def P : Fin 16 → Fin 8 → Bool :=
  ![![false, true, true, true, true, false, false, false],
    ![false, false, true, false, false, true, false, false],
    ![true, false, true, true, true, false, false, false],
    ![false, true, false, true, false, true, false, true],
    ![true, true, false, false, true, true, false, true],
    ![true, false, true, false, true, false, true, true],
    ![true, false, true, false, true, true, true, false],
    ![true, false, true, false, true, false, true, true],
    ![true, true, true, false, false, false, true, false],
    ![true, true, false, true, false, true, true, true],
    ![false, false, false, true, false, false, false, true],
    ![true, false, true, false, true, true, false, true],
    ![false, false, false, false, true, true, true, false],
    ![false, true, false, true, false, false, true, true],
    ![false, true, false, true, false, false, true, false],
    ![false, true, false, true, false, true, false, false]]

def L (i : Fin 8) : Fin 16 := ⟨i.val, by omega⟩
def R (j : Fin 8) : Fin 16 := ⟨j.val + 8, by omega⟩

theorem balanced : ∀ d : Fin 8, (univ.filter (fun v : Fin 16 => P v d = true)).card = 8 := by
  decide

def Plays (i j d : Fin 8) : Prop := P (L i) d ≠ P (R j) d

instance (i j d : Fin 8) : Decidable (Plays i j d) := by unfold Plays; infer_instance

/-- `36` times the fractional point. -/
def y : Fin 8 → Fin 8 → Fin 8 → ℕ :=
  ![![![18, 0, 0, 18, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 20, 10, 6], ![0, 0, 6, 0, 0, 0, 0, 30], ![18, 18, 0, 0, 0, 0, 0, 0], ![0, 18, 0, 18, 0, 0, 0, 0], ![0, 0, 0, 0, 16, 0, 20, 0], ![0, 0, 30, 0, 0, 0, 6, 0], ![0, 0, 0, 0, 20, 16, 0, 0]],
    ![![18, 10, 0, 0, 0, 0, 8, 0], ![0, 12, 16, 0, 0, 0, 0, 8], ![0, 0, 0, 0, 0, 30, 0, 6], ![18, 0, 0, 0, 18, 0, 0, 0], ![0, 0, 0, 0, 18, 0, 18, 0], ![0, 14, 0, 0, 0, 0, 0, 22], ![0, 0, 0, 20, 0, 6, 10, 0], ![0, 0, 20, 16, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 12, 0, 24, 0], ![0, 0, 0, 0, 0, 14, 0, 22], ![0, 0, 12, 0, 24, 0, 0, 0], ![0, 0, 0, 36, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 22, 12, 0], ![0, 0, 22, 0, 0, 0, 0, 14], ![7, 29, 0, 0, 0, 0, 0, 0], ![29, 7, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 18, 18, 0, 0, 0, 0], ![36, 0, 0, 0, 0, 0, 0, 0], ![0, 36, 0, 0, 0, 0, 0, 0], ![0, 0, 18, 0, 18, 0, 0, 0], ![0, 0, 0, 18, 18, 0, 0, 0], ![0, 0, 0, 0, 0, 20, 16, 0], ![0, 0, 0, 0, 0, 16, 20, 0], ![0, 0, 0, 0, 0, 0, 0, 36]],
    ![![0, 0, 18, 0, 0, 14, 4, 0], ![0, 0, 0, 10, 0, 0, 26, 0], ![22, 0, 0, 0, 8, 6, 0, 0], ![0, 18, 18, 0, 0, 0, 0, 0], ![0, 18, 0, 0, 0, 0, 6, 12], ![14, 0, 0, 6, 0, 16, 0, 0], ![0, 0, 0, 0, 12, 0, 0, 24], ![0, 0, 0, 20, 16, 0, 0, 0]],
    ![![0, 5, 0, 0, 0, 0, 0, 31], ![0, 24, 0, 0, 12, 0, 0, 0], ![0, 0, 0, 27, 4, 0, 5, 0], ![0, 0, 0, 0, 0, 14, 22, 0], ![0, 0, 34, 0, 0, 2, 0, 0], ![0, 7, 0, 9, 20, 0, 0, 0], ![29, 0, 2, 0, 0, 0, 0, 5], ![7, 0, 0, 0, 0, 20, 9, 0]],
    ![![0, 14, 0, 0, 0, 22, 0, 0], ![0, 0, 9, 3, 24, 0, 0, 0], ![0, 0, 18, 9, 0, 0, 9, 0], ![0, 0, 0, 0, 0, 0, 0, 36], ![36, 0, 0, 0, 0, 0, 0, 0], ![0, 15, 0, 21, 0, 0, 0, 0], ![0, 7, 0, 3, 12, 14, 0, 0], ![0, 0, 9, 0, 0, 0, 27, 0]],
    ![![0, 7, 0, 0, 24, 0, 0, 5], ![0, 0, 11, 23, 0, 2, 0, 0], ![14, 0, 0, 0, 0, 0, 22, 0], ![0, 0, 0, 0, 0, 22, 14, 0], ![0, 0, 0, 0, 0, 12, 0, 24], ![22, 0, 14, 0, 0, 0, 0, 0], ![0, 0, 4, 13, 12, 0, 0, 7], ![0, 29, 7, 0, 0, 0, 0, 0]]]

lemma y_zero : ∀ i j d, ¬ Plays i j d → y i j d = 0 := by decide +kernel
lemma y_game : ∀ i j, ∑ d, y i j d = 36 := by decide +kernel
lemma y_left : ∀ i d, ∑ j, y i j d = 36 := by decide +kernel
lemma y_right : ∀ j d, ∑ i, y i j d = 36 := by decide +kernel

def x (i j d : Fin 8) : ℚ := (y i j d : ℚ) / 36

theorem frac_feasible :
    (∀ i j d, 0 ≤ x i j d) ∧ (∀ i j d, ¬ Plays i j d → x i j d = 0) ∧
    (∀ i j, ∑ d, x i j d = 1) ∧ (∀ i d, ∑ j, x i j d = 1) ∧ (∀ j d, ∑ i, x i j d = 1) := by
  refine ⟨fun i j d => by unfold x; positivity, fun i j d h => by simp [x, y_zero i j d h],
    fun i j => ?_, fun i d => ?_, fun j d => ?_⟩
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_game]; norm_num
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_left]; norm_num
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_right]; norm_num

/-- Rows of a schedule for left team `i`: injective, allowed days. -/
def cand (i : Fin 8) : List (List (Fin 8)) :=
  (List.finRange 8).flatMap fun a0 => if decide (Plays i 0 a0) then
    (List.finRange 8).flatMap fun a1 => if decide (Plays i 1 a1) && decide (a0 ≠ a1) then
    (List.finRange 8).flatMap fun a2 => if decide (Plays i 2 a2) && decide (a0 ≠ a2) && decide (a1 ≠ a2) then
    (List.finRange 8).flatMap fun a3 => if decide (Plays i 3 a3) && decide (a0 ≠ a3) && decide (a1 ≠ a3) && decide (a2 ≠ a3) then
    (List.finRange 8).flatMap fun a4 => if decide (Plays i 4 a4) && decide (a0 ≠ a4) && decide (a1 ≠ a4) && decide (a2 ≠ a4) && decide (a3 ≠ a4) then
    (List.finRange 8).flatMap fun a5 => if decide (Plays i 5 a5) && decide (a0 ≠ a5) && decide (a1 ≠ a5) && decide (a2 ≠ a5) && decide (a3 ≠ a5) && decide (a4 ≠ a5) then
    (List.finRange 8).flatMap fun a6 => if decide (Plays i 6 a6) && decide (a0 ≠ a6) && decide (a1 ≠ a6) && decide (a2 ≠ a6) && decide (a3 ≠ a6) && decide (a4 ≠ a6) && decide (a5 ≠ a6) then
    (List.finRange 8).flatMap fun a7 => if decide (Plays i 7 a7) && decide (a0 ≠ a7) && decide (a1 ≠ a7) && decide (a2 ≠ a7) && decide (a3 ≠ a7) && decide (a4 ≠ a7) && decide (a5 ≠ a7) && decide (a6 ≠ a7) then
    [[a0, a1, a2, a3, a4, a5, a6, a7]] else [] else [] else [] else [] else [] else [] else [] else []

def compat (a b : List (Fin 8)) : Bool :=
  (List.finRange 8).all fun j => decide (a.getD j.val 0 ≠ b.getD j.val 0)

def search : Bool :=
  (cand 3).all fun r3 =>
    (cand 0).all fun r0 => !(compat r3 r0) ||
    (cand 4).all fun r4 => !(compat r3 r4 && compat r0 r4) ||
    (cand 1).all fun r1 => !(compat r3 r1 && compat r0 r1 && compat r4 r1) ||
    (cand 6).all fun r6 => !(compat r3 r6 && compat r0 r6 && compat r4 r6 && compat r1 r6) ||
    (cand 5).all fun r5 => !(compat r3 r5 && compat r0 r5 && compat r4 r5 && compat r1 r5 && compat r6 r5) ||
    (cand 7).all fun r7 => !(compat r3 r7 && compat r0 r7 && compat r4 r7 && compat r1 r7 && compat r6 r7 && compat r5 r7) ||
    (cand 2).all fun r2 => !(compat r3 r2 && compat r0 r2 && compat r4 r2 && compat r1 r2 && compat r6 r2 && compat r5 r2 && compat r7 r2)

theorem search_true : search = true := by decide +kernel

lemma getD_ofFn (f : Fin 8 → Fin 8) (j : Fin 8) : (List.ofFn f).getD j.val 0 = f j := by
  fin_cases j <;> rfl

lemma mem_cand (i : Fin 8) (f : Fin 8 → Fin 8) (hf : Function.Injective f)
    (hp : ∀ j, Plays i j (f j)) : List.ofFn f ∈ cand i := by
  have : List.ofFn f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] := by simp [List.ofFn_succ]
  rw [this]
  simp [cand, List.mem_flatMap, hp, hf.ne_iff]

lemma compat_ofFn (f g : Fin 8 → Fin 8) (h : ∀ j, f j ≠ g j) :
    compat (List.ofFn f) (List.ofFn g) = true := by
  simp only [compat, List.all_eq_true, decide_eq_true_eq, getD_ofFn]
  exact fun j _ => h j

theorem no_latin : ¬ ∃ D : Fin 8 → Fin 8 → Fin 8, (∀ i j, Plays i j (D i j)) ∧
    (∀ i, Function.Injective (D i)) ∧ (∀ j, Function.Injective (fun i => D i j)) := by
  rintro ⟨D, hp, hr, hc⟩
  have hs := search_true
  have cd : ∀ i k, i ≠ k → ∀ j, D i j ≠ D k j := fun i k hik j h => hik (hc j h)
  have m : ∀ i, List.ofFn (D i) ∈ cand i := fun i => mem_cand i _ (hr i) (hp i)
  have c : ∀ i k, i ≠ k → compat (List.ofFn (D i)) (List.ofFn (D k)) = true :=
    fun i k h => compat_ofFn _ _ (cd i k h)
  simp only [search, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff] at hs
  have h1 := (hs _ (m 3) _ (m 0)).resolve_left (by rw [c 3 0 (by decide)]; decide)
  have h2 := (h1 _ (m 4)).resolve_left (by rw [c 3 4 (by decide), c 0 4 (by decide)]; decide)
  have h3 := (h2 _ (m 1)).resolve_left (by rw [c 3 1 (by decide), c 0 1 (by decide), c 4 1 (by decide)]; decide)
  have h4 := (h3 _ (m 6)).resolve_left (by rw [c 3 6 (by decide), c 0 6 (by decide), c 4 6 (by decide), c 1 6 (by decide)]; decide)
  have h5 := (h4 _ (m 5)).resolve_left (by rw [c 3 5 (by decide), c 0 5 (by decide), c 4 5 (by decide), c 1 5 (by decide), c 6 5 (by decide)]; decide)
  have h6 := (h5 _ (m 7)).resolve_left (by rw [c 3 7 (by decide), c 0 7 (by decide), c 4 7 (by decide), c 1 7 (by decide), c 6 7 (by decide), c 5 7 (by decide)]; decide)
  have hl := h6 _ (m 2)
  rw [c 3 2 (by decide), c 0 2 (by decide), c 4 2 (by decide), c 1 2 (by decide), c 6 2 (by decide), c 5 2 (by decide), c 7 2 (by decide)] at hl
  revert hl; decide

lemma exists_one {f : Fin 8 → ℕ} (h : ∑ d, f d = 1) : ∃ d, f d = 1 := by
  by_contra hne
  push Not at hne
  have hle : ∀ d, f d ≤ 1 := fun d => h ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ d)
  have : ∀ d, f d = 0 := fun d => by have := hle d; have := hne d; omega
  simp [this] at h

lemma two_le {f : Fin 8 → ℕ} {a b : Fin 8} (hab : a ≠ b) (ha : f a = 1) (hb : f b = 1) :
    2 ≤ ∑ d, f d := by
  have : ∑ d ∈ ({a, b} : Finset (Fin 8)), f d ≤ ∑ d, f d :=
    Finset.sum_le_sum_of_subset (subset_univ _)
  rw [Finset.sum_pair hab, ha, hb] at this
  exact this

/-- **No integral point**: the home-away table admits no schedule of `K_{8,8}`. -/
theorem no_integral : ¬ ∃ z : Fin 8 → Fin 8 → Fin 8 → ℕ,
    (∀ i j d, ¬ Plays i j d → z i j d = 0) ∧ (∀ i j, ∑ d, z i j d = 1) ∧
    (∀ i d, ∑ j, z i j d = 1) ∧ (∀ j d, ∑ i, z i j d = 1) := by
  rintro ⟨z, h0, hg, hl, hr⟩
  choose D hD using fun i j => exists_one (hg i j)
  apply no_latin
  refine ⟨D, fun i j => ?_, fun i j j' h => ?_, fun j i i' h => ?_⟩
  · by_contra hn; have := h0 i j _ hn; rw [hD i j] at this; exact one_ne_zero this
  · by_contra hne
    have := two_le (f := fun j'' => z i j'' (D i j)) hne (hD i j) (by show z i j' (D i j) = 1; rw [h]; exact hD i j')
    rw [hl] at this; omega
  · by_contra hne
    simp only at h
    have := two_le (f := fun i'' => z i'' j (D i j)) hne (hD i j) (by show z i' j (D i j) = 1; rw [h]; exact hD i' j)
    rw [hr] at this; omega

end HAP8


/-!
# A home-away table for `K_{9,9}` with a fractional schedule but no schedule

**AI-assisted proof (Claude)**

Same statements as `HAPBipartite.lean`, for 9 teams on each side.
-/

namespace HAP9

open Finset

def P : Fin 18 → Fin 9 → Bool :=
  ![![false, true, true, true, true, false, false, false, false],
    ![false, false, true, false, false, true, false, false, true],
    ![true, false, true, true, true, false, false, false, false],
    ![false, true, false, true, false, true, false, true, false],
    ![true, true, false, false, true, true, false, true, true],
    ![true, false, true, false, true, false, true, true, true],
    ![true, false, true, false, true, true, true, false, true],
    ![true, false, true, false, true, false, true, true, true],
    ![true, false, true, false, true, true, false, true, true],
    ![true, true, true, false, false, false, true, false, false],
    ![true, true, false, true, false, true, true, true, false],
    ![false, false, false, true, false, false, false, true, false],
    ![true, false, true, false, true, true, false, true, false],
    ![false, false, false, false, true, true, true, false, true],
    ![false, true, false, true, false, false, true, true, false],
    ![false, true, false, true, false, false, true, false, true],
    ![false, true, false, true, false, true, false, false, true],
    ![false, true, false, true, false, false, true, false, false]]

def L (i : Fin 9) : Fin 18 := ⟨i.val, by omega⟩
def R (j : Fin 9) : Fin 18 := ⟨j.val + 9, by omega⟩

theorem balanced : ∀ d : Fin 9, (univ.filter (fun v : Fin 18 => P v d = true)).card = 9 := by
  decide

def Plays (i j d : Fin 9) : Prop := P (L i) d ≠ P (R j) d

instance (i j d : Fin 9) : Decidable (Plays i j d) := by unfold Plays; infer_instance

/-- `12` times the fractional point. -/
def y : Fin 9 → Fin 9 → Fin 9 → ℕ :=
  ![![![6, 0, 0, 6, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 11, 0, 1, 0], ![0, 0, 0, 0, 3, 0, 0, 9, 0], ![6, 6, 0, 0, 0, 0, 0, 0, 0], ![0, 6, 0, 6, 0, 0, 0, 0, 0], ![0, 0, 9, 0, 0, 0, 1, 2, 0], ![0, 0, 0, 0, 8, 0, 0, 0, 4], ![0, 0, 3, 0, 0, 1, 0, 0, 8], ![0, 0, 0, 0, 1, 0, 11, 0, 0]],
    ![![6, 6, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 12, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 10, 0, 2, 0], ![6, 0, 0, 0, 6, 0, 0, 0, 0], ![0, 0, 6, 0, 6, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 10, 2], ![0, 0, 0, 0, 0, 0, 12, 0, 0], ![0, 6, 6, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 10]],
    ![![0, 0, 0, 0, 0, 0, 12, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 11, 0], ![11, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 12, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 12], ![0, 0, 0, 0, 12, 0, 0, 0, 0], ![0, 9, 3, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 11, 0, 0, 0], ![1, 3, 8, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 6, 6, 0, 0, 0, 0, 0], ![12, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 12, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 6, 0, 6, 0, 0, 0, 0], ![0, 0, 0, 6, 6, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 11, 0, 0], ![0, 0, 0, 0, 0, 4, 0, 0, 8], ![0, 0, 0, 0, 0, 0, 0, 8, 4], ![0, 0, 0, 0, 0, 7, 1, 4, 0]],
    ![![0, 0, 6, 0, 0, 0, 0, 6, 0], ![0, 0, 0, 0, 0, 0, 12, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 12], ![0, 6, 6, 0, 0, 0, 0, 0, 0], ![0, 6, 0, 0, 0, 0, 0, 6, 0], ![0, 0, 0, 5, 0, 7, 0, 0, 0], ![3, 0, 0, 0, 4, 5, 0, 0, 0], ![4, 0, 0, 0, 8, 0, 0, 0, 0], ![5, 0, 0, 7, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 9, 0, 0, 1, 2], ![0, 12, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 11, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 11, 0, 0], ![0, 0, 1, 0, 0, 11, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 10], ![9, 0, 0, 0, 0, 0, 0, 3, 0], ![0, 0, 0, 8, 3, 0, 1, 0, 0], ![0, 0, 0, 4, 0, 0, 0, 8, 0]],
    ![![0, 3, 0, 0, 0, 9, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 12], ![0, 0, 0, 11, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 12, 0], ![12, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 9, 3, 0, 0, 0, 0, 0, 0], ![0, 0, 9, 0, 0, 3, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 11, 0, 0], ![0, 0, 0, 1, 11, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 2, 10], ![0, 0, 0, 0, 12, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 11, 0, 0], ![0, 0, 0, 0, 0, 11, 1, 0, 0], ![0, 0, 5, 0, 0, 1, 0, 6, 0], ![6, 3, 0, 3, 0, 0, 0, 0, 0], ![0, 3, 0, 9, 0, 0, 0, 0, 0], ![0, 6, 2, 0, 0, 0, 0, 4, 0], ![6, 0, 4, 0, 0, 0, 0, 0, 2]],
    ![![0, 3, 0, 0, 3, 3, 0, 3, 0], ![0, 0, 12, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 9, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 12], ![0, 0, 0, 0, 0, 0, 12, 0, 0], ![4, 0, 0, 4, 0, 4, 0, 0, 0], ![0, 0, 0, 3, 0, 0, 0, 9, 0], ![8, 0, 0, 4, 0, 0, 0, 0, 0], ![0, 9, 0, 0, 0, 3, 0, 0, 0]]]

lemma y_zero : ∀ i j d, ¬ Plays i j d → y i j d = 0 := by decide +kernel
lemma y_game : ∀ i j, ∑ d, y i j d = 12 := by decide +kernel
lemma y_left : ∀ i d, ∑ j, y i j d = 12 := by decide +kernel
lemma y_right : ∀ j d, ∑ i, y i j d = 12 := by decide +kernel

def x (i j d : Fin 9) : ℚ := (y i j d : ℚ) / 12

theorem frac_feasible :
    (∀ i j d, 0 ≤ x i j d) ∧ (∀ i j d, ¬ Plays i j d → x i j d = 0) ∧
    (∀ i j, ∑ d, x i j d = 1) ∧ (∀ i d, ∑ j, x i j d = 1) ∧ (∀ j d, ∑ i, x i j d = 1) := by
  refine ⟨fun i j d => by unfold x; positivity, fun i j d h => by simp [x, y_zero i j d h],
    fun i j => ?_, fun i d => ?_, fun j d => ?_⟩
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_game]; norm_num
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_left]; norm_num
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_right]; norm_num

end HAP9

namespace HAP9
open Sat

/-- Variable number of "left team `i` meets right team `j` on day `d`". -/
def vr (i j d : Fin 9) : ℕ := 81 * i.val + 9 * j.val + d.val

def fins : List (Fin 9) := List.finRange 9

/-- The clauses: one day per game, one opponent per team and day, allowed days only. -/
def allClauses : List (List Literal) :=
  (fins.flatMap fun i => fins.map fun j => fins.map fun d => Literal.pos (vr i j d)) ++
  (fins.flatMap fun i => fins.flatMap fun j => fins.flatMap fun d =>
    (fins.filter fun e => d < e).map fun e => [Literal.neg (vr i j d), Literal.neg (vr i j e)]) ++
  (fins.flatMap fun i => fins.map fun d => fins.map fun j => Literal.pos (vr i j d)) ++
  (fins.flatMap fun i => fins.flatMap fun d => fins.flatMap fun j =>
    (fins.filter fun t => j < t).map fun t => [Literal.neg (vr i j d), Literal.neg (vr i t d)]) ++
  (fins.flatMap fun j => fins.map fun d => fins.map fun i => Literal.pos (vr i j d)) ++
  (fins.flatMap fun j => fins.flatMap fun d => fins.flatMap fun i =>
    (fins.filter fun t => i < t).map fun t => [Literal.neg (vr i j d), Literal.neg (vr t j d)]) ++
  (fins.flatMap fun i => fins.flatMap fun j =>
    (fins.filter fun d => ¬ Plays i j d).map fun d => [Literal.neg (vr i j d)])

end HAP9

open Lean Elab Command Meta Mathlib.Tactic.Sat in
elab "lrat_core " n:ident c:ident cnf:str lrat:str : command => do
  Command.liftTermElabM do
    let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
    let cnf ← IO.FS.readFile (dir / cnf.getString)
    let lrat ← IO.FS.readFile (dir / lrat.getString)
    let (_, ctx, _, pf) ← fromLRATAux cnf lrat n.getId
    addDecl <| Declaration.defnDecl
      { name := c.getId, levelParams := [], type := mkConst ``Sat.Fmla,
        value := ctx, hints := .abbrev, safety := .safe }
    let ty ← inferType pf
    addDecl <| Declaration.thmDecl { name := n.getId, levelParams := [], type := ty, value := pf }

lrat_core HAP9.refuted HAP9.ctx "hap9.cnf" "hap9.lrat"

open Lean Elab Command Meta in
elab "kernel_rfl " n:ident a:ident b:ident : command => do
  Command.liftTermElabM do
    let ty ← mkEq (mkConst a.getId) (mkConst b.getId)
    let pf ← mkEqRefl (mkConst b.getId)
    addDecl <| Declaration.thmDecl { name := n.getId, levelParams := [], type := ty, value := pf }

set_option maxRecDepth 1000000 in
kernel_rfl HAP9.ctx_eq HAP9.ctx HAP9.allClauses

namespace HAP9
open Finset Sat

lemma satisfies_iff (v : Valuation) (c : List Literal) : v.satisfies c ↔ ¬ ∀ l ∈ c, v.neg l := by
  induction c with
  | nil => simp [Valuation.satisfies]
  | cons l c ih => simp only [Valuation.satisfies, ih, List.forall_mem_cons]; tauto

lemma vr_inj {i j d i' j' d' : Fin 9} (h : vr i j d = vr i' j' d') : i = i' ∧ j = j' ∧ d = d' := by
  unfold vr at h
  have := i.isLt; have := j.isLt; have := d.isLt; have := i'.isLt; have := j'.isLt; have := d'.isLt
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> omega

theorem no_latin : ¬ ∃ D : Fin 9 → Fin 9 → Fin 9, (∀ i j, Plays i j (D i j)) ∧
    (∀ i, Function.Injective (D i)) ∧ (∀ j, Function.Injective (fun i => D i j)) := by
  rintro ⟨D, hp, hr, hc⟩
  have hs : ∀ i, Function.Surjective (D i) := fun i => Finite.injective_iff_surjective.mp (hr i)
  have hs' : ∀ j, Function.Surjective (fun i => D i j) :=
    fun j => Finite.injective_iff_surjective.mp (hc j)
  let v : Valuation := fun n => ∃ i j d : Fin 9, vr i j d = n ∧ D i j = d
  have hv : ∀ i j d, v (vr i j d) ↔ D i j = d := by
    intro i j d; constructor
    · rintro ⟨i', j', d', he, hd⟩; obtain ⟨rfl, rfl, rfl⟩ := vr_inj he; exact hd
    · intro h; exact ⟨i, j, d, rfl, h⟩
  have hfin : ∀ x : Fin 9, x ∈ fins := fun x => List.mem_finRange x
  have ok : ∀ c ∈ allClauses, v.satisfies c := by
    intro c hc
    rw [satisfies_iff]
    simp only [allClauses, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hc
    rcases hc with ((((((⟨i, -, j, -, rfl⟩ | ⟨i, -, j, -, d, -, e, ⟨-, hde⟩, rfl⟩) |
      ⟨i, -, d, -, rfl⟩) | ⟨i, -, d, -, j, -, t, ⟨-, hjt⟩, rfl⟩) | ⟨j, -, d, -, rfl⟩) |
      ⟨j, -, d, -, i, -, t, ⟨-, hit⟩, rfl⟩) | ⟨i, -, j, -, d, ⟨-, hpl⟩, rfl⟩)
    · intro hall
      have := hall _ (List.mem_map_of_mem (hfin (D i j)))
      exact this ((hv _ _ _).2 rfl)
    · intro hall
      have h1 : v (vr i j d) := hall _ List.mem_cons_self
      have h2 : v (vr i j e) := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hv] at h1 h2; rw [h1] at h2; subst h2; exact lt_irrefl _ hde
    · intro hall
      obtain ⟨j, hj⟩ := hs i d
      have := hall _ (List.mem_map_of_mem (hfin j))
      exact this ((hv _ _ _).2 hj)
    · intro hall
      have h1 : v (vr i j d) := hall _ List.mem_cons_self
      have h2 : v (vr i t d) := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hv] at h1 h2
      have := hr i (h1.trans h2.symm); subst this; exact lt_irrefl _ hjt
    · intro hall
      obtain ⟨i, hi⟩ := hs' j d
      have := hall _ (List.mem_map_of_mem (hfin i))
      exact this ((hv _ _ _).2 hi)
    · intro hall
      have h1 : v (vr i j d) := hall _ List.mem_cons_self
      have h2 : v (vr t j d) := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hv] at h1 h2
      have := hc j (h1.trans h2.symm); subst this; exact lt_irrefl _ hit
    · intro hall
      have h1 : v (vr i j d) := hall _ List.mem_cons_self
      rw [hv] at h1; subst h1; exact hpl (hp i j)
  have hsat : v.satisfies_fmla ctx := ⟨fun c hc => by rw [ctx_eq] at hc; exact ok c hc⟩
  exact refuted v hsat

lemma exists_one {f : Fin 9 → ℕ} (h : ∑ d, f d = 1) : ∃ d, f d = 1 := by
  by_contra hne
  push Not at hne
  have hle : ∀ d, f d ≤ 1 := fun d => h ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ d)
  have : ∀ d, f d = 0 := fun d => by have := hle d; have := hne d; omega
  simp [this] at h

lemma two_le {f : Fin 9 → ℕ} {a b : Fin 9} (hab : a ≠ b) (ha : f a = 1) (hb : f b = 1) :
    2 ≤ ∑ d, f d := by
  have : ∑ d ∈ ({a, b} : Finset (Fin 9)), f d ≤ ∑ d, f d :=
    Finset.sum_le_sum_of_subset (subset_univ _)
  rw [Finset.sum_pair hab, ha, hb] at this
  exact this

/-- **No integral point**: the home-away table admits no schedule of `K_{9,9}`. -/
theorem no_integral : ¬ ∃ z : Fin 9 → Fin 9 → Fin 9 → ℕ,
    (∀ i j d, ¬ Plays i j d → z i j d = 0) ∧ (∀ i j, ∑ d, z i j d = 1) ∧
    (∀ i d, ∑ j, z i j d = 1) ∧ (∀ j d, ∑ i, z i j d = 1) := by
  rintro ⟨z, h0, hg, hl, hr⟩
  choose D hD using fun i j => exists_one (hg i j)
  apply no_latin
  refine ⟨D, fun i j => ?_, fun i j j' h => ?_, fun j i i' h => ?_⟩
  · by_contra hn; have := h0 i j _ hn; rw [hD i j] at this; exact one_ne_zero this
  · by_contra hne
    have := two_le (f := fun j'' => z i j'' (D i j)) hne (hD i j) (by show z i j' (D i j) = 1; rw [h]; exact hD i j')
    rw [hl] at this; omega
  · by_contra hne
    simp only at h
    have := two_le (f := fun i'' => z i'' j (D i j)) hne (hD i j) (by show z i' j (D i j) = 1; rw [h]; exact hD i' j)
    rw [hr] at this; omega

end HAP9


/-! ## Every `k ≥ 5` -/

/-- A balanced home-away table for `K_{k,k}` (left and right teams and days indexed by a type of
size `k`) whose relaxation has a rational point but no integral point. -/
def Counterexample (k : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α), Fintype.card α = k ∧
  ∃ (PL PR : α → α → Bool),
    (∀ d, (∑ v, if PL v d then 1 else 0) + (∑ v, if PR v d then 1 else 0) = k) ∧
    (∃ x : α → α → α → ℚ, (∀ a b d, 0 ≤ x a b d) ∧ (∀ a b d, PL a d = PR b d → x a b d = 0) ∧
      (∀ a b, ∑ d, x a b d = 1) ∧ (∀ a d, ∑ b, x a b d = 1) ∧ (∀ b d, ∑ a, x a b d = 1)) ∧
    ¬ ∃ z : α → α → α → ℕ, (∀ a b d, PL a d = PR b d → z a b d = 0) ∧
      (∀ a b, ∑ d, z a b d = 1) ∧ (∀ a d, ∑ b, z a b d = 1) ∧ (∀ b d, ∑ a, z a b d = 1)

theorem counterexample_5 : Counterexample 5 := by
  refine ⟨Fin 5, inferInstance, inferInstance, Fintype.card_fin _,
    fun i d => HAP.P (HAP.L i) d, fun j d => HAP.P (HAP.R j) d, ?_, ⟨HAP.x, ?_⟩, ?_⟩
  · decide
  · obtain ⟨h1, h2, h3, h4, h5⟩ := HAP.frac_feasible
    exact ⟨h1, fun a b d h => h2 a b d (fun h' => h' h), h3, h4, h5⟩
  · rintro ⟨z, h0, hg, hl, hr⟩
    exact HAP.no_integral ⟨z, fun a b d h => h0 a b d (not_not.mp h), hg, hl, hr⟩

theorem counterexample_6 : Counterexample 6 := by
  refine ⟨Fin 6, inferInstance, inferInstance, Fintype.card_fin _,
    fun i d => HAP6.P (HAP6.L i) d, fun j d => HAP6.P (HAP6.R j) d, ?_, ⟨HAP6.x, ?_⟩, ?_⟩
  · decide
  · obtain ⟨h1, h2, h3, h4, h5⟩ := HAP6.frac_feasible
    exact ⟨h1, fun a b d h => h2 a b d (fun h' => h' h), h3, h4, h5⟩
  · rintro ⟨z, h0, hg, hl, hr⟩
    exact HAP6.no_integral ⟨z, fun a b d h => h0 a b d (not_not.mp h), hg, hl, hr⟩

theorem counterexample_7 : Counterexample 7 := by
  refine ⟨Fin 7, inferInstance, inferInstance, Fintype.card_fin _,
    fun i d => HAP7.P (HAP7.L i) d, fun j d => HAP7.P (HAP7.R j) d, ?_, ⟨HAP7.x, ?_⟩, ?_⟩
  · decide
  · obtain ⟨h1, h2, h3, h4, h5⟩ := HAP7.frac_feasible
    exact ⟨h1, fun a b d h => h2 a b d (fun h' => h' h), h3, h4, h5⟩
  · rintro ⟨z, h0, hg, hl, hr⟩
    exact HAP7.no_integral ⟨z, fun a b d h => h0 a b d (not_not.mp h), hg, hl, hr⟩

theorem counterexample_8 : Counterexample 8 := by
  refine ⟨Fin 8, inferInstance, inferInstance, Fintype.card_fin _,
    fun i d => HAP8.P (HAP8.L i) d, fun j d => HAP8.P (HAP8.R j) d, ?_, ⟨HAP8.x, ?_⟩, ?_⟩
  · decide
  · obtain ⟨h1, h2, h3, h4, h5⟩ := HAP8.frac_feasible
    exact ⟨h1, fun a b d h => h2 a b d (fun h' => h' h), h3, h4, h5⟩
  · rintro ⟨z, h0, hg, hl, hr⟩
    exact HAP8.no_integral ⟨z, fun a b d h => h0 a b d (not_not.mp h), hg, hl, hr⟩

theorem counterexample_9 : Counterexample 9 := by
  refine ⟨Fin 9, inferInstance, inferInstance, Fintype.card_fin _,
    fun i d => HAP9.P (HAP9.L i) d, fun j d => HAP9.P (HAP9.R j) d, ?_, ⟨HAP9.x, ?_⟩, ?_⟩
  · decide
  · obtain ⟨h1, h2, h3, h4, h5⟩ := HAP9.frac_feasible
    exact ⟨h1, fun a b d h => h2 a b d (fun h' => h' h), h3, h4, h5⟩
  · rintro ⟨z, h0, hg, hl, hr⟩
    exact HAP9.no_integral ⟨z, fun a b d h => h0 a b d (not_not.mp h), hg, hl, hr⟩

theorem counterexample_pad (m : ℕ) (hm : 5 ≤ m) : Counterexample (5 + m) := by
  haveI : NeZero m := ⟨by omega⟩
  refine ⟨HAP.T m, inferInstance, inferInstance, by simp [HAP.T], HAP.PL m, HAP.PR m,
    HAP.pad_balanced m hm, ⟨HAP.xp m hm, ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := HAP.pad_frac m hm
    exact ⟨h1, fun a b d h => h2 a b d (fun h' => h' h), h3, h4, h5⟩
  · rintro ⟨z, h0, hg, hl, hr⟩
    exact HAP.pad_no_integral m ⟨z, fun a b d h => h0 a b d (not_not.mp h), hg, hl, hr⟩

/-- **Main theorem.** For every `k ≥ 5`, `K_{k,k}` is not B-factorizable. -/
theorem not_B_factorizable (k : ℕ) (hk : 5 ≤ k) : Counterexample k := by
  rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ 10 ≤ k by omega) with h|h|h|h|h|h
  · subst h; exact counterexample_5
  · subst h; exact counterexample_6
  · subst h; exact counterexample_7
  · subst h; exact counterexample_8
  · subst h; exact counterexample_9
  · obtain ⟨m, rfl⟩ : ∃ m, k = 5 + m := ⟨k - 5, by omega⟩
    exact counterexample_pad m (by omega)

#print axioms not_B_factorizable
