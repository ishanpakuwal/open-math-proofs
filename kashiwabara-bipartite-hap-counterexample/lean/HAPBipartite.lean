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

end HAP

#print axioms HAP.frac_feasible
#print axioms HAP.no_integral
