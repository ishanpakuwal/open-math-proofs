import Mathlib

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

#print axioms HAP.frac_feasible
#print axioms HAP.no_integral
#print axioms HAP.pad_balanced
#print axioms HAP.pad_frac
#print axioms HAP.pad_no_integral
