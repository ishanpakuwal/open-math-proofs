import Mathlib

/-! Symbolic part: alternating order, the substitution φ(0)=1, φ(1)=100, the set Y. -/

namespace NB
open Classical

abbrev Sq := ℕ → Bool

def sh (k : ℕ) (w : Sq) : Sq := fun i => w (i + k)

def cons (b : Bool) (v : Sq) : Sq := fun i => match i with
  | 0 => b
  | i + 1 => v i

@[simp] lemma cons_zero (b : Bool) (v : Sq) : cons b v 0 = b := rfl
@[simp] lemma cons_succ (b : Bool) (v : Sq) (i : ℕ) : cons b v (i+1) = v i := rfl
@[simp] lemma sh_apply (k : ℕ) (w : Sq) (i : ℕ) : sh k w i = w (i + k) := rfl

lemma eta (w : Sq) : w = cons (w 0) (sh 1 w) := by
  funext i; cases i <;> simp

@[simp] lemma sh_one_cons (b : Bool) (v : Sq) : sh 1 (cons b v) = v := by
  funext i; simp

lemma sh_sh (j k : ℕ) (w : Sq) : sh j (sh k w) = sh (j + k) w := by
  funext i; simp [Nat.add_assoc]

@[simp] lemma sh_zero (w : Sq) : sh 0 w = w := by funext i; simp

/-- alternating order, first difference at (0-based) index `k` -/
def ALtAt (k : ℕ) (v w : Sq) : Prop :=
  (∀ i < k, v i = w i) ∧ v k ≠ w k ∧ (v k = false ↔ Even k)

def ALt (v w : Sq) : Prop := ∃ k, ALtAt k v w

def ALe (v w : Sq) : Prop := v = w ∨ ALt v w

lemma altAt_cons {k : ℕ} {b : Bool} {v w : Sq} :
    ALtAt (k+1) (cons b v) (cons b w) ↔ ALtAt k w v := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => (h1 (i+1) (by omega)).symm, fun h => h2 (by simpa using h.symm), ?_⟩
    simp only [cons_succ] at h2 h3
    rw [Nat.even_add_one] at h3
    cases hv : v k <;> cases hw : w k <;> simp_all
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ?_, by simpa using (Ne.symm h2), ?_⟩
    · cases i with
      | zero => rfl
      | succ i => simpa using (h1 i (by omega)).symm
    simp only [cons_succ]
    rw [Nat.even_add_one]
    cases hv : v k <;> cases hw : w k <;> simp_all

lemma alt_cons {b : Bool} {v w : Sq} : ALt (cons b v) (cons b w) ↔ ALt w v := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact absurd rfl hk.2.1
    | succ k => exact ⟨k, altAt_cons.1 hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k+1, altAt_cons.2 hk⟩

lemma ale_cons {b : Bool} {v w : Sq} : ALe (cons b v) (cons b w) ↔ ALe w v := by
  unfold ALe; rw [alt_cons]
  constructor
  · rintro (h | h)
    · left; have := congrArg (sh 1) h; simpa using this.symm
    · right; exact h
  · rintro (h | h)
    · left; rw [h]
    · right; exact h

lemma alt_irrefl (v : Sq) : ¬ ALt v v := by
  rintro ⟨k, -, h, -⟩; exact h rfl

lemma alt_trans {a b c : Sq} (h1 : ALt a b) (h2 : ALt b c) : ALt a c := by
  obtain ⟨k, hk1, hk2, hk3⟩ := h1
  obtain ⟨l, hl1, hl2, hl3⟩ := h2
  rcases lt_trichotomy k l with h | h | h
  · refine ⟨k, fun i hi => (hk1 i hi).trans (hl1 i (by omega)), ?_, ?_⟩
    · rw [← hl1 k h]; exact hk2
    · exact hk3
  · subst h
    exfalso
    have e : (a k = false) ↔ (b k = false) := hk3.trans hl3.symm
    apply hk2
    cases ha : a k <;> cases hb : b k <;> simp_all
  · refine ⟨l, fun i hi => (hk1 i (by omega)).trans (hl1 i hi), ?_, ?_⟩
    · rw [hk1 l h]; exact hl2
    · rw [hk1 l h]; exact hl3

lemma alt_total {v w : Sq} (h : v ≠ w) : ALt v w ∨ ALt w v := by
  have hex : ∃ k, v k ≠ w k := by
    by_contra hc; push_neg at hc; exact h (funext hc)
  let k := Nat.find hex
  have hk : v k ≠ w k := Nat.find_spec hex
  have hlt : ∀ i < k, v i = w i := fun i hi => by
    have := Nat.find_min hex hi; push_neg at this; exact this
  by_cases he : (v k = false ↔ Even k)
  · left; exact ⟨k, hlt, hk, he⟩
  · right
    refine ⟨k, fun i hi => (hlt i hi).symm, Ne.symm hk, ?_⟩
    cases hv : v k <;> cases hw : w k <;> simp_all

lemma ale_trans {a b c : Sq} (h1 : ALe a b) (h2 : ALe b c) : ALe a c := by
  rcases h1 with rfl | h1
  · exact h2
  rcases h2 with rfl | h2
  · exact Or.inr h1
  · exact Or.inr (alt_trans h1 h2)

lemma alt_of_alt_ale {a b c : Sq} (h1 : ALt a b) (h2 : ALe b c) : ALt a c := by
  rcases h2 with rfl | h2
  · exact h1
  · exact alt_trans h1 h2

lemma alt_of_ale_alt {a b c : Sq} (h1 : ALe a b) (h2 : ALt b c) : ALt a c := by
  rcases h1 with rfl | h1
  · exact h2
  · exact alt_trans h1 h2

lemma not_alt_of_ale {a b : Sq} (h : ALe a b) : ¬ ALt b a := by
  intro h'
  exact alt_irrefl _ (alt_of_ale_alt h h')

lemma ale_of_not_alt {a b : Sq} (h : ¬ ALt b a) : ALe a b := by
  by_cases he : a = b
  · exact Or.inl he
  · rcases alt_total he with h1 | h1
    · exact Or.inr h1
    · exact absurd h1 h

/-- agreement on a long enough prefix preserves a strict comparison -/
lemma altAt_congr {k : ℕ} {a b a' b' : Sq} (h : ALtAt k a b)
    (ha : ∀ i ≤ k, a' i = a i) (hb : ∀ i ≤ k, b' i = b i) : ALtAt k a' b' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi => by rw [ha i hi.le, hb i hi.le]; exact h1 i hi, ?_, ?_⟩
  · rw [ha k le_rfl, hb k le_rfl]; exact h2
  · rw [ha k le_rfl]; exact h3

/-! ### The substitution -/

def L (b : Bool) : ℕ := if b then 3 else 1

/-- start of the `j`-th block of φ(t) -/
def pos : Sq → ℕ → ℕ
  | _, 0 => 0
  | t, j + 1 => L (t 0) + pos (sh 1 t) j

noncomputable def phi (t : Sq) : Sq := fun m => decide (∃ j, pos t j = m)

lemma pos_cons (b : Bool) (t : Sq) (j : ℕ) : pos (cons b t) (j+1) = L b + pos t j := by
  simp [pos]

lemma pos_succ (t : Sq) (j : ℕ) : pos t (j+1) = pos t j + L (t j) := by
  induction j generalizing t with
  | zero => simp [pos]
  | succ j ih =>
    rw [pos, ih (sh 1 t), pos]; simp; ring

lemma L_pos (b : Bool) : 1 ≤ L b := by cases b <;> simp [L]

lemma pos_strict (t : Sq) : StrictMono (pos t) := by
  apply strictMono_nat_of_lt_succ
  intro j; rw [pos_succ]; have := L_pos (t j); omega

lemma le_pos (t : Sq) (j : ℕ) : j ≤ pos t j := (pos_strict t).id_le j

lemma pos_le (t : Sq) (j : ℕ) : pos t j ≤ 3 * j := by
  induction j with
  | zero => simp [pos]
  | succ j ih => rw [pos_succ]; have : L (t j) ≤ 3 := by cases t j <;> simp [L]
                 omega

lemma phi_true_iff (t : Sq) (m : ℕ) : phi t m = true ↔ ∃ j, pos t j = m := by
  simp [phi]

lemma phi_cons_false (t : Sq) : phi (cons false t) = cons true (phi t) := by
  funext m
  cases m with
  | zero => rw [cons_zero, phi_true_iff]; exact ⟨0, rfl⟩
  | succ m =>
    simp only [cons_succ]
    apply Bool.eq_iff_iff.2
    rw [phi_true_iff, phi_true_iff]
    constructor
    · rintro ⟨j, hj⟩
      cases j with
      | zero => simp [pos] at hj
      | succ j => rw [pos_cons] at hj; simp [L] at hj; exact ⟨j, by omega⟩
    · rintro ⟨j, hj⟩; exact ⟨j+1, by rw [pos_cons]; simp [L]; omega⟩

lemma phi_cons_true (t : Sq) :
    phi (cons true t) = cons true (cons false (cons false (phi t))) := by
  funext m
  apply Bool.eq_iff_iff.2
  rcases m with _ | _ | _ | m
  · simp [phi_true_iff]; exact ⟨0, rfl⟩
  · simp only [phi_true_iff, cons_succ, cons_zero]
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨j, hj⟩
    cases j with
    | zero => simp [pos] at hj
    | succ j => rw [pos_cons] at hj; simp [L] at hj; omega
  · simp only [phi_true_iff, cons_succ, cons_zero]
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨j, hj⟩
    cases j with
    | zero => simp [pos] at hj
    | succ j => rw [pos_cons] at hj; simp [L] at hj; omega
  · simp only [phi_true_iff, cons_succ]
    constructor
    · rintro ⟨j, hj⟩
      cases j with
      | zero => simp [pos] at hj
      | succ j => rw [pos_cons] at hj; simp [L] at hj; exact ⟨j, by omega⟩
    · rintro ⟨j, hj⟩; exact ⟨j+1, by rw [pos_cons]; simp [L]; omega⟩

lemma phi_zero (t : Sq) : phi t 0 = true := by
  rw [phi_true_iff]; exact ⟨0, rfl⟩

lemma phi_eq (t : Sq) : phi t = if t 0 then cons true (cons false (cons false (phi (sh 1 t))))
    else cons true (phi (sh 1 t)) := by
  conv_lhs => rw [eta t]
  cases t 0
  · simp [phi_cons_false]
  · simp [phi_cons_true]

/-- φ strictly preserves the alternating order -/
lemma phi_mono_at : ∀ (k : ℕ) (x y : Sq), ALtAt k x y → ALt (phi x) (phi y) := by
  intro k
  induction k with
  | zero =>
    intro x y h
    obtain ⟨-, h2, h3⟩ := h
    have hx : x 0 = false := by simpa using h3
    have hy : y 0 = true := by cases hy : y 0 <;> simp_all
    rw [eta x, eta y, hx, hy, phi_cons_false, phi_cons_true]
    refine ⟨1, fun i hi => ?_, ?_, ?_⟩
    · have : i = 0 := by omega
      subst this; rfl
    · simp [phi_zero]
    · simp [phi_zero]
  | succ k ih =>
    intro x y h
    have h0 : x 0 = y 0 := h.1 0 (by omega)
    rw [eta x, eta y, h0] at h ⊢
    have h' := ih _ _ (altAt_cons.1 h)
    cases y 0
    · rw [phi_cons_false, phi_cons_false, alt_cons]; exact h'
    · rw [phi_cons_true, phi_cons_true, alt_cons, alt_cons, alt_cons]; exact h'

lemma phi_mono {x y : Sq} (h : ALt x y) : ALt (phi x) (phi y) := by
  obtain ⟨k, hk⟩ := h; exact phi_mono_at k x y hk

lemma phi_mono_le {x y : Sq} (h : ALe x y) : ALe (phi x) (phi y) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (phi_mono h)

lemma phi_inj {x y : Sq} (h : phi x = phi y) : x = y := by
  by_contra hne
  rcases alt_total hne with h1 | h1
  · have := phi_mono h1; rw [h] at this; exact alt_irrefl _ this
  · have := phi_mono h1; rw [h] at this; exact alt_irrefl _ this

lemma sh_phi_pos (t : Sq) (j : ℕ) : sh (pos t j) (phi t) = phi (sh j t) := by
  induction j generalizing t with
  | zero => simp [pos]
  | succ j ih =>
    have hL : sh (L (t 0)) (phi t) = phi (sh 1 t) := by
      conv_lhs => rw [eta t]
      cases t 0
      · rw [phi_cons_false]; simp [L]
      · rw [phi_cons_true]; simp only [L, if_true]
        funext i; simp
    rw [pos, Nat.add_comm, ← sh_sh, hL, ih, sh_sh, Nat.add_comm]

lemma phi_after_pos (t : Sq) (j : ℕ) : phi t (pos t j + 1) = !(t j) := by
  have h := congrFun (sh_phi_pos t j) 1
  simp only [sh_apply] at h
  rw [show 1 + pos t j = pos t j + 1 by ring] at h
  rw [h, phi_eq]
  simp only [sh_apply, zero_add]
  cases t j <;> simp [phi_zero]

lemma pos_congr {t t' : Sq} {j : ℕ} (h : ∀ i < j, t i = t' i) : pos t j = pos t' j := by
  induction j with
  | zero => simp [pos]
  | succ j ih => rw [pos_succ, pos_succ, ih (fun i hi => h i (by omega)), h j (by omega)]

/-! ### zeros -/

def zeros : ℕ → Sq → Sq
  | 0, s => s
  | a + 1, s => cons false (zeros a s)

lemma zeros_lt (a : ℕ) (s : Sq) (i : ℕ) (h : i < a) : zeros a s i = false := by
  induction a generalizing i with
  | zero => omega
  | succ a ih => cases i with
    | zero => rfl
    | succ i => simp [zeros]; exact ih i (by omega)

lemma zeros_add (a : ℕ) (s : Sq) (i : ℕ) : zeros a s (i + a) = s i := by
  induction a generalizing i with
  | zero => rfl
  | succ a ih => rw [show i + (a+1) = (i + a) + 1 by ring]; simp [zeros, ih]

lemma sh_zeros (a : ℕ) (s : Sq) : sh a (zeros a s) = s := by
  funext i; simp [zeros_add]

end NB
