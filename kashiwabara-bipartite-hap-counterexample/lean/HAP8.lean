import Mathlib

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

#print axioms HAP8.balanced
#print axioms HAP8.frac_feasible
#print axioms HAP8.no_integral
