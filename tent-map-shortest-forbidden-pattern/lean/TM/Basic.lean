import Mathlib

/-! Words over {L = false, R = true}, the tent (unimodal) order, and Lemma 0. -/

open Finset

namespace TM

abbrev Wd := ℕ → Bool

def sh (w : Wd) (k : ℕ) : Wd := fun n => w (n + k)

/-- parity of the number of `R`s among the first `d` letters -/
def par (u : Wd) (d : ℕ) : Bool :=
  decide (((range d).filter (fun i => u i = true)).card % 2 = 1)

/-- tent order: first difference at `d`; the smaller word has `L` there when the common prefix
has an even number of `R`s, and `R` when odd. -/
def TLt (u v : Wd) : Prop := ∃ d, (∀ i < d, u i = v i) ∧ u d ≠ v d ∧ u d = par u d

lemma par_congr {u v : Wd} {d : ℕ} (h : ∀ i < d, u i = v i) : par u d = par v d := by
  unfold par
  rw [Finset.filter_congr (q := fun i => v i = true)]
  intro i hi
  simp only [mem_range] at hi
  rw [h i hi]

lemma first_eq {u v : Wd} {d d' : ℕ} (h1 : ∀ i < d, u i = v i) (h2 : u d ≠ v d)
    (h1' : ∀ i < d', u i = v i) (h2' : u d' ≠ v d') : d = d' := by
  rcases lt_trichotomy d d' with h | h | h
  · exact absurd (h1' d h) h2
  · exact h
  · exact absurd (h1 d' h) h2'

lemma TLt_asymm {u v : Wd} (h : TLt u v) : ¬ TLt v u := by
  rintro ⟨d', a', b', c'⟩
  obtain ⟨d, a, b, c⟩ := h
  have := first_eq a b (fun i hi => (a' i hi).symm) (fun e => b' e.symm)
  subst this
  have hp : par u d = par v d := par_congr a
  apply b
  rw [c, c', hp]

lemma TLt_irrefl (u : Wd) : ¬ TLt u u := by
  rintro ⟨d, -, b, -⟩
  exact b rfl

lemma TLt_of_agree {u v u' v' : Wd} {d : ℕ} (a : ∀ i < d, u i = v i) (b : u d ≠ v d)
    (c : u d = par u d) (hu : ∀ i ≤ d, u' i = u i) (hv : ∀ i ≤ d, v' i = v i) : TLt u' v' := by
  refine ⟨d, fun i hi => ?_, ?_, ?_⟩
  · rw [hu i hi.le, hv i hi.le, a i hi]
  · rw [hu d le_rfl, hv d le_rfl]; exact b
  · rw [hu d le_rfl, c]
    exact (par_congr (fun i hi => (hu i hi.le).symm))

lemma TLt_agree {u v u' v' : Wd} (h : TLt u v) (hu : ∀ i, u' i = u i) (hv : ∀ i, v' i = v i) :
    TLt u' v' := by
  obtain ⟨d, a, b, c⟩ := h
  exact TLt_of_agree a b c (fun i _ => hu i) (fun i _ => hv i)

lemma par_zero {u : Wd} {d : ℕ} (h : ∀ i < d, u i = false) : par u d = false := by
  unfold par
  rw [Finset.filter_false_of_mem]
  · simp
  · intro i hi
    simp only [mem_range] at hi
    simp [h i hi]

lemma par_one {u : Wd} {d : ℕ} (hd : 0 < d) (h0 : u 0 = true)
    (h : ∀ i, 0 < i → i < d → u i = false) : par u d = true := by
  unfold par
  have : (range d).filter (fun i => u i = true) = {0} := by
    ext i
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hi, hu⟩
      by_contra hne
      have := h i (Nat.pos_of_ne_zero hne) hi
      simp_all
    · rintro rfl
      exact ⟨hd, h0⟩
  rw [this]
  simp

/-- one word starts with `L`, the other with `R` -/
lemma lt_LR {u v : Wd} (hu : u 0 = false) (hv : v 0 = true) : TLt u v :=
  ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _), by rw [hu, hv]; simp,
    by rw [par_zero (fun i hi => absurd hi (Nat.not_lt_zero _))]; exact hu⟩

/-- `u` has a longer leading run of `L`s than `v` -/
lemma lt_run {u v : Wd} {b : ℕ} (hu : ∀ i ≤ b, u i = false) (hv : ∀ i < b, v i = false)
    (hvb : v b = true) : TLt u v :=
  ⟨b, fun i hi => by rw [hu i hi.le, hv i hi], by rw [hu b le_rfl, hvb]; simp,
    by rw [par_zero (fun i hi => hu i hi.le)]; exact hu b le_rfl⟩

/-- both words start with one `R` and then agree on `L`s up to `d`, where `u` has `R`
and `v` has `L`: then `u < v`. -/
lemma lt_R1 {u v : Wd} {d : ℕ} (hd : 0 < d) (hu0 : u 0 = true) (hv0 : v 0 = true)
    (hu : ∀ i, 0 < i → i < d → u i = false) (hv : ∀ i, 0 < i → i < d → v i = false)
    (hud : u d = true) (hvd : v d = false) : TLt u v := by
  refine ⟨d, fun i hi => ?_, by rw [hud, hvd]; simp, by rw [hud, par_one hd hu0 hu]⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; rw [hu0, hv0]
  · rw [hu i h hi, hv i h hi]

/-! The level word `K m = (R L^{m-2})^∞` (itinerary of `c_m`). -/

def K (m : ℕ) : Wd := fun n => decide (n % (m - 1) = 0)

lemma K_zero (m : ℕ) : K m 0 = true := by simp [K]

lemma K_small {m i : ℕ} (h1 : 0 < i) (h2 : i < m - 1) : K m i = false := by
  simp [K, Nat.mod_eq_of_lt h2]; omega

lemma K_period (m n j : ℕ) : K m (n + j * (m - 1)) = K m n := by
  simp [K, Nat.add_mul_mod_self_right]

/-- `Good m w`: every shift `k ≥ 1` is at most `K m`, i.e. sup_{k≥1} T^k y ≤ c_m. -/
def Good (m : ℕ) (w : Wd) : Prop := ∀ k, 1 ≤ k → ¬ TLt (K m) (sh w k)

lemma notgt_L {m : ℕ} {u : Wd} (hu : u 0 = false) : ¬ TLt (K m) u :=
  TLt_asymm (lt_LR hu (K_zero m))

lemma notgt_blk {m : ℕ} {u : Wd} {a : ℕ} (hm : 3 ≤ m) (ha : a + 3 ≤ m) (h0 : u 0 = true)
    (hL : ∀ i, 0 < i → i ≤ a → u i = false) (hR : u (a + 1) = true) : ¬ TLt (K m) u := by
  apply TLt_asymm
  apply lt_R1 (Nat.succ_pos a) h0 (K_zero m) (fun i h1 h2 => hL i h1 (by omega))
    (fun i h1 h2 => K_small h1 (by omega)) hR (K_small (by omega) (by omega))

lemma notgt_K {m : ℕ} {u : Wd} (hu : ∀ n, u n = K m n) : ¬ TLt (K m) u := by
  intro h
  exact TLt_irrefl _ (TLt_agree h (fun _ => rfl) (fun n => (hu n).symm) |>
    fun h' => by simpa using h')

end TM
