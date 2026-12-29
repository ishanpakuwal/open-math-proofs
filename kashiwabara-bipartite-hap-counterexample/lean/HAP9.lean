import Mathlib
import Mathlib.Tactic.Sat.FromLRAT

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

#print axioms HAP9.balanced
#print axioms HAP9.frac_feasible
#print axioms HAP9.no_integral
