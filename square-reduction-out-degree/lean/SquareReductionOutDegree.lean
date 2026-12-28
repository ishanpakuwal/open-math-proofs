import Mathlib

/-! Definitions copied from google-deepmind/formal-papers PaperLib
(Combinatorics/Words/SquareReduction.lean and Bifix.lean). -/

namespace List

/-- The finite set of all words of exact length `ℓ` over a finite alphabet `α`. -/
def wordsOfLength (α : Type*) [Fintype α] [DecidableEq α] (ℓ : ℕ) : Finset (List α) :=
  (Finset.univ : Finset (Fin ℓ → α)).image ofFn

/-- A single square reduction step `w → w'` replacing a contiguous nonempty square factor `x ++ x`
inside `w = u ++ x ++ x ++ v` with a single copy `w' = u ++ x ++ v`. -/
def SquareStep {α : Type*} (w w' : List α) : Prop :=
  ∃ u x v : List α, x ≠ [] ∧ w = u ++ x ++ x ++ v ∧ w' = u ++ x ++ v

/-- Out-degree of `w : List α` in the square-reduction digraph: the number of distinct words
reachable from `w` in a single square reduction step. -/
noncomputable def squareReductOutDeg {α : Type*} (w : List α) : ℕ :=
  {w' : List α | SquareStep w w'}.ncard

/-- Maximum out-degree in the square-reduction digraph over words of length `n` on `Fin k`. -/
noncomputable def maxSquareReductOutDeg (k n : ℕ) : ℕ :=
  (wordsOfLength (Fin k) n).sup squareReductOutDeg

/-- Open out-degree conjecture of Grytczuk and Stankiewicz (2020): for every alphabet size `k ≥ 2`
and word length `n`, every word of length `n` over `Fin k` has at most `n` single-step square
reducts (`maxSquareReductOutDeg k n ≤ n`). -/
def MaxSquareReductOutDegConjecture : Prop := ∀ k ≥ 2, ∀ n : ℕ, maxSquareReductOutDeg k n ≤ n

end List

set_option linter.unusedSectionVars false

namespace SqOut

variable {α : Type*} [LinearOrder α]

/-- the strict letter order `<` (b = true) or its reverse (b = false) -/
def rel (b : Bool) (x y : α) : Prop := if b then x < y else y < x

lemma rel_irrefl (b : Bool) (x : α) : ¬ rel b x x := by
  cases b <;> simp [rel]

lemma rel_asymm {b : Bool} {x y : α} (h : rel b x y) : ¬ rel b y x := by
  cases b <;> simp [rel] at * <;> exact le_of_lt h

lemma rel_trans {b : Bool} {x y z : α} (h1 : rel b x y) (h2 : rel b y z) : rel b x z := by
  cases b <;> simp [rel] at * <;> [exact h2.trans h1; exact h1.trans h2]

lemma rel_not {b : Bool} {x y : α} (h : rel b x y) : ¬ rel (!b) x y := by
  cases b <;> simp [rel] at * <;> exact le_of_lt h

/-- lexicographic order on lists; a proper prefix is smaller -/
def lexLt (b : Bool) : List α → List α → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => rel b x y ∨ (x = y ∧ lexLt b xs ys)

@[simp] lemma lexLt_nil_nil (b : Bool) : ¬ lexLt b ([] : List α) [] := by simp [lexLt]
@[simp] lemma lexLt_nil_cons (b : Bool) (y : α) (ys) : lexLt b ([] : List α) (y :: ys) := by
  simp [lexLt]
@[simp] lemma lexLt_cons_nil (b : Bool) (x : α) (xs) : ¬ lexLt b (x :: xs) ([] : List α) := by
  simp [lexLt]
@[simp] lemma lexLt_cons_cons (b : Bool) (x y : α) (xs ys) :
    lexLt b (x :: xs) (y :: ys) ↔ rel b x y ∨ (x = y ∧ lexLt b xs ys) := by
  simp [lexLt]

lemma lexLt_nil_right (b : Bool) (x : List α) : ¬ lexLt b x [] := by
  cases x <;> simp

lemma lexLt_irrefl (b : Bool) : ∀ x : List α, ¬ lexLt b x x
  | [] => by simp
  | x :: xs => by simp [rel_irrefl, lexLt_irrefl b xs]

lemma lexLt_asymm (b : Bool) : ∀ x y : List α, lexLt b x y → ¬ lexLt b y x
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    simp only [lexLt_cons_cons]
    rintro (h | ⟨rfl, h⟩) (h' | ⟨h1, h'⟩)
    · exact rel_asymm h h'
    · subst h1; exact rel_irrefl b _ h
    · exact rel_irrefl b _ h'
    · exact lexLt_asymm b xs ys h h'

lemma lexLt_trans (b : Bool) : ∀ x y z : List α, lexLt b x y → lexLt b y z → lexLt b x z
  | [], [], _ => by simp
  | [], _ :: _, [] => by simp
  | [], _ :: _, _ :: _ => by simp
  | _ :: _, [], _ => by simp
  | _ :: _, _ :: _, [] => by simp
  | x :: xs, y :: ys, z :: zs => by
    simp only [lexLt_cons_cons]
    rintro (h | ⟨rfl, h⟩) (h' | ⟨rfl, h'⟩)
    · exact Or.inl (rel_trans h h')
    · exact Or.inl h
    · exact Or.inl h'
    · exact Or.inr ⟨rfl, lexLt_trans b xs ys zs h h'⟩

lemma lexLt_total (b : Bool) : ∀ x y : List α, x ≠ y → lexLt b x y ∨ lexLt b y x
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    intro hne
    simp only [lexLt_cons_cons]
    by_cases hxy : x = y
    · subst hxy
      have : xs ≠ ys := fun h => hne (by rw [h])
      rcases lexLt_total b xs ys this with h | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · cases b <;> simp only [rel] <;> rcases lt_or_gt_of_ne hxy with h | h <;> simp [h]

lemma lexLt_append_left (b : Bool) (x y : List α) : ∀ u : List α,
    lexLt b (u ++ x) (u ++ y) ↔ lexLt b x y
  | [] => by simp
  | c :: u => by simp [rel_irrefl, lexLt_append_left b x y u]

lemma lexLt_prefix (b : Bool) (z : List α) (hz : z ≠ []) : ∀ x : List α, lexLt b x (x ++ z)
  | [] => by cases z with | nil => exact absurd rfl hz | cons _ _ => simp
  | c :: x => by simp [lexLt_prefix b z hz x]

lemma lexLt_diff (b : Bool) {c d : α} (h : rel b c d) (u x y : List α) :
    lexLt b (u ++ c :: x) (u ++ d :: y) := by
  rw [lexLt_append_left]; simp [h]

/-- if `s < m` then either `s` is a prefix of `m`, or the comparison survives any extension -/
lemma lexLt_cases (b : Bool) : ∀ s m : List α, lexLt b s m →
    (∃ z, m = s ++ z) ∨ ∀ t t', lexLt b (s ++ t) (m ++ t')
  | [], _, _ => Or.inl ⟨_, rfl⟩
  | _ :: _, [], h => by simp at h
  | c :: s, d :: m, h => by
    simp only [lexLt_cons_cons] at h
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inr fun t t' => by simp [h]
    · rcases lexLt_cases b s m h with ⟨z, rfl⟩ | h2
      · exact Or.inl ⟨z, rfl⟩
      · exact Or.inr fun t t' => by simp [h2 t t']

/-- Lyndon word (with respect to `rel b`): smaller than every proper nonempty suffix -/
def Lyn (b : Bool) (x : List α) : Prop :=
  ∀ y z : List α, x = y ++ z → y ≠ [] → z ≠ [] → lexLt b x z

/-- a word smaller than or equal to all its rotations, with no nontrivial rotation fixing it,
is Lyndon -/
lemma lyn_of_min (b : Bool) (m0 : List α)
    (hmin : ∀ r < m0.length, ¬ lexLt b (m0.rotate r) m0)
    (hprim : ∀ r, 0 < r → r < m0.length → m0.rotate r ≠ m0) : Lyn b m0 := by
  intro y z hyz hy hz
  have hylen : 0 < y.length := List.length_pos_iff.mpr hy
  have hzlen : 0 < z.length := List.length_pos_iff.mpr hz
  have hlen : m0.length = y.length + z.length := by rw [hyz, List.length_append]
  have hne : m0 ≠ z := by intro h; rw [h] at hlen; omega
  rcases lexLt_total b m0 z hne with h | h
  · exact h
  exfalso
  have rot1 : m0.rotate y.length = z ++ y := by rw [hyz, List.rotate_append_length_eq]
  rcases lexLt_cases b z m0 h with ⟨y', hy'⟩ | h2
  · -- m0 = z ++ y'
    have hy'len : y'.length = y.length := by
      have := congrArg List.length hy'; rw [List.length_append] at this; omega
    have rot2 : m0.rotate z.length = y' ++ z := by rw [hy', List.rotate_append_length_eq]
    have h1 : ¬ lexLt b y y' := by
      intro hh
      apply hmin y.length (by omega)
      rw [rot1]; conv => rhs; rw [hy']
      exact (lexLt_append_left b _ _ z).mpr hh
    have h2 : ¬ lexLt b y' y := by
      intro hh
      apply hmin z.length (by omega)
      rw [rot2]; conv => rhs; rw [hyz]
      rcases lexLt_cases b y' y hh with ⟨w, hw⟩ | h3
      · have : w = [] := by
          have := congrArg List.length hw; rw [List.length_append] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst this; simp at hw; subst hw; exact absurd hh (lexLt_irrefl b _)
      · simpa using h3 z z
    have hyy : y = y' := by
      by_contra hne'
      rcases lexLt_total b y y' hne' with h3 | h3
      · exact h1 h3
      · exact h2 h3
    subst hyy
    apply hprim y.length hylen (by omega)
    rw [rot1, ← hy']
  · apply hmin y.length (by omega)
    rw [rot1]; simpa using h2 y []

/-- windows of a sequence -/
def win (f : ℕ → α) (a len : ℕ) : List α := (List.range len).map (fun t => f (a + t))

@[simp] lemma length_win (f : ℕ → α) (a len : ℕ) : (win f a len).length = len := by simp [win]

@[simp] lemma getElem_win (f : ℕ → α) (a len k : ℕ) (h : k < (win f a len).length) :
    (win f a len)[k] = f (a + k) := by simp [win]

lemma win_add (f : ℕ → α) (a x y : ℕ) : win f a (x + y) = win f a x ++ win f (a + x) y := by
  simp only [win, List.range_add, List.map_append, List.map_map]
  congr 1; apply List.map_congr_left; intro t _; simp [Nat.add_assoc]

lemma win_succ_left (f : ℕ → α) (a x : ℕ) : win f a (x + 1) = f a :: win f (a + 1) x := by
  rw [Nat.add_comm, win_add]; simp [win]

lemma win_succ_right (f : ℕ → α) (a x : ℕ) : win f a (x + 1) = win f a x ++ [f (a + x)] := by
  rw [win_add]; simp [win]

lemma win_congr (f : ℕ → α) {a c len : ℕ} (h : ∀ t < len, f (a + t) = f (c + t)) :
    win f a len = win f c len := by
  apply List.ext_getElem (by simp); intro k h1 h2; simp only [getElem_win]
  exact h k (by simpa using h1)

/-- `f` has period `q` on the interval `[s, e)` -/
def Per (f : ℕ → α) (s e q : ℕ) : Prop := ∀ t, s ≤ t → t + q < e → f (t + q) = f t

lemma Per.mod {f : ℕ → α} {s e q : ℕ} (hp : Per f s e q) {x y : ℕ}
    (hx : s ≤ x) (hy : y < e) (hxy : x ≤ y) (hm : x % q = y % q) : f x = f y := by
  have hd : q ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp hm
  obtain ⟨j, hj⟩ := hd
  have hy' : y = x + q * j := by omega
  subst hy'
  clear hm hxy hj
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih (by nlinarith)
    rw [h1]; rw [show x + q * (j + 1) = (x + q * j) + q by ring]
    exact (hp _ (by nlinarith) (by nlinarith)).symm

lemma Per.mod' {f : ℕ → α} {s e q : ℕ} (hp : Per f s e q) {x y : ℕ}
    (hx : s ≤ x) (hx' : x < e) (hy : s ≤ y) (hy' : y < e) (hm : x % q = y % q) : f x = f y := by
  rcases le_total x y with h | h
  · exact hp.mod hx hy' h hm
  · exact (hp.mod hy hx' h hm.symm).symm

lemma Per.mul {f : ℕ → α} {s e q : ℕ} (hp : Per f s e q) (j : ℕ) : Per f s e (j * q) := by
  intro t ht hte
  exact (hp.mod ht hte (by omega) (by simp [Nat.add_mul_mod_self_right])).symm


/-! ## The key disjointness lemmas -/

lemma lyn_first_last {f : ℕ → α} {b : Bool} {a q : ℕ} (h : Lyn b (win f a q)) (hq : 2 ≤ q) :
    rel b (f a) (f (a + (q - 1))) := by
  have e1 : win f a q = win f a (q - 1) ++ [f (a + (q - 1))] := by
    rw [← win_succ_right]; congr 1; omega
  have hy : win f a (q - 1) ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this; omega
  have hl := h _ _ e1 hy (by simp)
  have e2 : win f a q = f a :: win f (a + 1) (q - 1) := by
    rw [← win_succ_left]; congr 1; omega
  rw [e2] at hl
  simp only [lexLt_cons_cons] at hl
  rcases hl with hl | ⟨_, hl⟩
  · exact hl
  · exact absurd hl (lexLt_nil_right b _)

/-- same order, different root lengths at the same position: impossible -/
lemma key_same_order {f : ℕ → α} {n i1 e1 q1 e2 q2 a : ℕ} {b : Bool}
    (hq1 : 0 < q1) (hlt : q1 < q2)
    (per1 : Per f i1 e1 q1) (hb1 : e1 < n → rel b (f e1) (f (e1 - q1)))
    (ha1 : i1 ≤ a) (hae1 : a + q1 ≤ e1)
    (lyn2 : Lyn b (win f a q2)) (hae2 : a + q2 ≤ e2) (he2 : e2 ≤ n) : False := by
  have hv : win f a q2 = win f a q1 ++ win f (a + q1) (q2 - q1) := by
    rw [← win_add]; congr 1; omega
  have hz : win f (a + q1) (q2 - q1) ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this; omega
  have hy : win f a q1 ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this; omega
  have hlex := lyn2 _ _ hv hy hz
  rcases le_or_gt (a + q2) e1 with hc | hc
  · have hz' : win f (a + q1) (q2 - q1) = win f a (q2 - q1) := by
      apply win_congr; intro t ht
      have := per1 (a + t) (by omega) (by omega)
      rw [← this]; congr 1; ring
    have hv' : win f a q2 = win f a (q2 - q1) ++ win f (a + (q2 - q1)) q1 := by
      rw [← win_add]; congr 1; omega
    have : lexLt b (win f (a + q1) (q2 - q1)) (win f a q2) := by
      rw [hz', hv']
      refine lexLt_prefix b _ ?_ _
      intro h0; have := congrArg List.length h0; simp at this; omega
    exact lexLt_asymm b _ _ hlex this
  · set t0 := e1 - a - q1 with ht0
    have hb := hb1 (by omega)
    have hv2 : win f a q2 = win f a t0 ++ f (a + t0) :: win f (a + t0 + 1) (q2 - t0 - 1) := by
      rw [← win_succ_left, ← win_add]; congr 1; omega
    have hz2 : win f (a + q1) (q2 - q1) =
        win f (a + q1) t0 ++ f (a + q1 + t0) :: win f (a + q1 + t0 + 1) (q2 - q1 - t0 - 1) := by
      rw [← win_succ_left, ← win_add]; congr 1; omega
    have hw : win f (a + q1) t0 = win f a t0 := by
      apply win_congr; intro t ht
      have := per1 (a + t) (by omega) (by omega)
      rw [← this]; congr 1; ring
    have e1' : a + q1 + t0 = e1 := by omega
    have e2' : a + t0 = e1 - q1 := by omega
    have : lexLt b (win f (a + q1) (q2 - q1)) (win f a q2) := by
      rw [hz2, hv2, hw, e1', e2']; exact lexLt_diff b hb _ _ _
    exact lexLt_asymm b _ _ hlex this

/-- different orders at the same position: both roots have length one -/
lemma key_diff_order {f : ℕ → α} {i1 e1 q1 i2 e2 q2 a : ℕ} {b : Bool}
    (hq1 : 0 < q1) (hq2 : 0 < q2)
    (per1 : Per f i1 e1 q1) (ha1 : i1 < a) (hae1 : a + q1 ≤ e1) (lyn1 : Lyn b (win f a q1))
    (per2 : Per f i2 e2 q2) (ha2 : i2 < a) (hae2 : a + q2 ≤ e2) (lyn2 : Lyn (!b) (win f a q2)) :
    q1 = 1 ∧ q2 = 1 := by
  have last1 : f (a + (q1 - 1)) = f (a - 1) := by
    have := per1 (a - 1) (by omega) (by omega)
    rw [← this]; congr 1; omega
  have last2 : f (a + (q2 - 1)) = f (a - 1) := by
    have := per2 (a - 1) (by omega) (by omega)
    rw [← this]; congr 1; omega
  rcases Nat.lt_or_ge q1 2 with h1 | h1 <;> rcases Nat.lt_or_ge q2 2 with h2 | h2
  · omega
  · exfalso
    have r2 := lyn_first_last lyn2 h2
    have : f (a - 1) = f a := by
      have := last1; rw [show q1 - 1 = 0 by omega, Nat.add_zero] at this; exact this.symm
    rw [last2, this] at r2; exact rel_irrefl _ _ r2
  · exfalso
    have r1 := lyn_first_last lyn1 h1
    have : f (a - 1) = f a := by
      have := last2; rw [show q2 - 1 = 0 by omega, Nat.add_zero] at this; exact this.symm
    rw [last1, this] at r1; exact rel_irrefl _ _ r1
  · exfalso
    have r1 := lyn_first_last lyn1 h1
    have r2 := lyn_first_last lyn2 h2
    rw [last1] at r1; rw [last2] at r2
    exact rel_not r1 r2

/-- same root length at the same position: same right end -/
lemma key_same_end {f : ℕ → α} {n e1 i2 e2 q a : ℕ} {b1 : Bool}
    (hb1 : e1 < n → rel b1 (f e1) (f (e1 - q))) (hae1 : a + q ≤ e1)
    (per2 : Per f i2 e2 q) (ha2 : i2 < a) (he2 : e2 ≤ n) (hlt : e1 < e2) : False := by
  have hb := hb1 (by omega)
  have := per2 (e1 - q) (by omega) (by omega)
  rw [show e1 - q + q = e1 by omega] at this
  rw [this] at hb; exact rel_irrefl _ _ hb

/-- data attached to a square occurrence `(i, l)` -/
structure Data (f : ℕ → α) (n i l : ℕ) where
  q : ℕ
  e : ℕ
  m : ℕ
  a : ℕ
  b : Bool
  hq : 0 < q
  hm : 0 < m
  hl : l = m * q
  per : Per f i e q
  he : e ≤ n
  hie : i + 2 * l ≤ e
  hb : e < n → rel b (f e) (f (e - q))
  ha : i < a
  ham : a + m * q ≤ e
  ham' : e < a + (m + 1) * q
  lyn : Lyn b (win f a q)

lemma Data.hq_le {f : ℕ → α} {n i l : ℕ} (D : Data f n i l) : D.a + D.q ≤ D.e := by
  have := D.ham; have : D.q ≤ D.m * D.q := Nat.le_mul_of_pos_left _ D.hm; omega

lemma key {f : ℕ → α} {n i1 l1 i2 l2 : ℕ} (D1 : Data f n i1 l1) (D2 : Data f n i2 l2)
    (h : D1.a = D2.a) : D1.q = D2.q ∧ D1.e = D2.e ∧ l1 = l2 := by
  have h1 := D1.hq_le
  have h2 := D2.hq_le
  have hqq : D1.q = D2.q := by
    by_cases hb : D1.b = D2.b
    · rcases lt_trichotomy D1.q D2.q with hlt | heq | hgt
      · exfalso
        exact key_same_order D1.hq hlt D1.per (hb ▸ D1.hb) D1.ha.le h1
          (h ▸ hb ▸ D2.lyn) (by omega) D2.he
      · exact heq
      · exfalso
        exact key_same_order D2.hq hgt D2.per (hb ▸ D2.hb) D2.ha.le h2
          (h ▸ D1.lyn) (by omega) D1.he
    · have hb' : D2.b = !D1.b := by cases h1b : D1.b <;> cases h2b : D2.b <;> simp_all
      have l2 := D2.lyn; rw [hb', ← h] at l2
      have := key_diff_order D1.hq D2.hq D1.per D1.ha h1 D1.lyn D2.per (h ▸ D2.ha) (by omega) l2
      omega
  have hee : D1.e = D2.e := by
    rcases lt_trichotomy D1.e D2.e with hlt | heq | hgt
    · exfalso
      exact key_same_end D1.hb h1 (hqq ▸ D2.per) (h ▸ D2.ha) D2.he hlt
    · exact heq
    · exfalso
      exact key_same_end D2.hb h2 (hqq.symm ▸ D1.per) (h.symm ▸ D1.ha) D1.he hgt
  refine ⟨hqq, hee, ?_⟩
  have hmm : D1.m = D2.m := by
    have a1 := D1.ham; have a2 := D1.ham'; have a3 := D2.ham; have a4 := D2.ham'
    rw [hqq, hee, h] at *
    rcases lt_trichotomy D1.m D2.m with hlt | heq | hgt
    · exfalso
      have : (D1.m + 1) * D2.q ≤ D2.m * D2.q := Nat.mul_le_mul_right _ hlt
      omega
    · exact heq
    · exfalso
      have : (D2.m + 1) * D2.q ≤ D1.m * D2.q := Nat.mul_le_mul_right _ hgt
      omega
  rw [D1.hl, D2.hl, hmm, hqq]


/-! ## Every square occurrence carries data -/

/-- `(i, l)` is a square occurrence in `f` restricted to `[0, n)` -/
def Occ (f : ℕ → α) (n i l : ℕ) : Prop :=
  0 < l ∧ i + 2 * l ≤ n ∧ ∀ t < l, f (i + t) = f (i + l + t)

lemma exists_min_lex (b : Bool) (g : ℕ → List α) (S : Finset ℕ) (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ a' ∈ S, ¬ lexLt b (g a') (g a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS
  | insert x S hx ih =>
    rcases S.eq_empty_or_nonempty with hS0 | hS0
    · subst hS0; refine ⟨x, by simp, ?_⟩; intro a' ha'; simp at ha'; subst ha'
      exact lexLt_irrefl b _
    obtain ⟨a, haS, ha⟩ := ih hS0
    by_cases hxa : lexLt b (g x) (g a)
    · refine ⟨x, by simp, ?_⟩
      intro a' ha'
      rcases Finset.mem_insert.mp ha' with rfl | ha'
      · exact lexLt_irrefl b _
      · exact fun hh => ha a' ha' (lexLt_trans b _ _ _ hh hxa)
    · refine ⟨a, Finset.mem_insert_of_mem haS, ?_⟩
      intro a' ha'
      rcases Finset.mem_insert.mp ha' with rfl | ha'
      · exact hxa
      · exact ha a' ha'

lemma rotate_win {f : ℕ → α} {i e q a a' r : ℕ} (per : Per f i e q) (hq : 0 < q)
    (ha : i ≤ a) (hae : a + q ≤ e) (ha' : i ≤ a') (hae' : a' + q ≤ e)
    (hmod : a' % q = (a + r) % q) : (win f a q).rotate r = win f a' q := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.length_rotate, length_win] at h1
  rw [List.getElem_rotate]
  simp only [getElem_win, length_win]
  have hk : (k + r) % q < q := Nat.mod_lt _ hq
  apply per.mod' (by omega) (by omega) (by omega) (by omega)
  rw [Nat.add_mod_mod, Nat.add_mod a' k, hmod, ← Nat.add_mod]
  congr 1; ring

theorem exists_data {f : ℕ → α} {n i l : ℕ} (ho : Occ f n i l) : Nonempty (Data f n i l) := by
  classical
  obtain ⟨hl, hin, hsq⟩ := ho
  have perl : Per f i (i + 2 * l) l := by
    intro t ht hte
    have := hsq (t - i) (by omega)
    rw [show i + (t - i) = t by omega, show i + l + (t - i) = t + l by omega] at this
    exact this.symm
  have hP : ∃ q, 0 < q ∧ q ∣ l ∧ Per f i (i + 2 * l) q := ⟨l, hl, dvd_rfl, perl⟩
  obtain ⟨q, ⟨hq, hqdvd, perq⟩, hqmin⟩ : ∃ q, (0 < q ∧ q ∣ l ∧ Per f i (i + 2 * l) q) ∧
      ∀ g < q, ¬ (0 < g ∧ g ∣ l ∧ Per f i (i + 2 * l) g) :=
    ⟨Nat.find hP, Nat.find_spec hP, fun g hg => Nat.find_min hP hg⟩
  have hql : q ≤ l := Nat.le_of_dvd hl hqdvd
  -- the right end of the run
  have hE : ∃ d, i + 2 * l + d = n ∨ (i + 2 * l + d < n ∧ f (i + 2 * l + d) ≠ f (i + 2 * l + d - q)) :=
    ⟨n - (i + 2 * l), Or.inl (by omega)⟩
  obtain ⟨d, hdspec, hdmin, hdle⟩ : ∃ d, (i + 2 * l + d = n ∨
      (i + 2 * l + d < n ∧ f (i + 2 * l + d) ≠ f (i + 2 * l + d - q))) ∧
      (∀ d' < d, ¬ (i + 2 * l + d' = n ∨
      (i + 2 * l + d' < n ∧ f (i + 2 * l + d') ≠ f (i + 2 * l + d' - q)))) ∧
      d ≤ n - (i + 2 * l) :=
    ⟨Nat.find hE, Nat.find_spec hE, fun d' hd' => Nat.find_min hE hd',
      Nat.find_min' hE (Or.inl (by omega))⟩
  obtain ⟨e, hedef⟩ : ∃ e, e = i + 2 * l + d := ⟨_, rfl⟩
  have he : e ≤ n := by omega
  have per : Per f i e q := by
    intro t ht hte
    by_cases hw : t + q < i + 2 * l
    · exact perq t ht hw
    · have := hdmin (t + q - (i + 2 * l)) (by omega)
      push Not at this
      have h2 := this.2 (by omega)
      rw [show i + 2 * l + (t + q - (i + 2 * l)) = t + q by omega,
        show t + q - q = t by omega] at h2
      exact h2
  have hne : e < n → f e ≠ f (e - q) := by
    intro hen
    rcases hdspec with h | h
    · omega
    · rw [hedef]; exact h.2
  set b : Bool := decide (f e < f (e - q)) with hbdef
  have hb : e < n → rel b (f e) (f (e - q)) := by
    intro hen
    have := hne hen
    by_cases hlt : f e < f (e - q)
    · simp [hbdef, rel, hlt]
    · simp only [hbdef, rel, hlt, decide_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm this)
  obtain ⟨m, hlm⟩ : ∃ m, l = m * q := ⟨l / q, (Nat.div_mul_cancel hqdvd).symm⟩
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hlm; omega
    · exact h0
  have hmq : q ≤ m * q := Nat.le_mul_of_pos_left _ hm
  have hie : i + 2 * l ≤ e := by omega
  have hm1 : (m + 1) * q = m * q + q := by ring
  obtain ⟨lo, hlodef⟩ : ∃ lo, lo = e - (m + 1) * q + 1 := ⟨_, rfl⟩
  have hlo : i < lo := by omega
  obtain ⟨a, haC, hamin⟩ := exists_min_lex b (fun x => win f x q) (Finset.Ico lo (lo + q))
    ⟨lo, by simp; omega⟩
  simp only [Finset.mem_Ico] at haC
  have hae : a + q ≤ e := by omega
  -- Lyndon property
  have hrot : ∀ r < q, ∃ a', lo ≤ a' ∧ a' < lo + q ∧ (win f a q).rotate r = win f a' q := by
    intro r hr
    refine ⟨lo + (a + r - lo) % q, by omega, by have := Nat.mod_lt (a + r - lo) hq; omega, ?_⟩
    apply rotate_win per hq (by omega) hae (by omega)
      (by have := Nat.mod_lt (a + r - lo) hq; omega)
    rw [Nat.add_mod_mod]; congr 1; omega
  have hprim : ∀ r, 0 < r → r < q → (win f a q).rotate r ≠ win f a q := by
    intro r hr0 hrq heq
    have hfix : ∀ k < q, f (a + (k + r) % q) = f (a + k) := by
      intro k hk
      have := List.getElem_of_eq heq (by simp; omega : k < ((win f a q).rotate r).length)
      rw [List.getElem_rotate] at this
      simpa using this
    set h : ℕ → α := fun k => f (a + k % q) with hhdef
    have hr1 : ∀ k, h (k + r) = h k := by
      intro k
      simp only [hhdef]
      rw [← Nat.mod_add_mod, hfix (k % q) (Nat.mod_lt _ hq)]
    have hrj : ∀ j k, h (k + r * j) = h k := by
      intro j; induction j with
      | zero => intro k; simp
      | succ j ih => intro k; rw [show k + r * (j + 1) = (k + r * j) + r by ring, hr1, ih]
    obtain ⟨j, -, hj⟩ := Nat.exists_mul_mod_eq_gcd (k := q) (n := r)
      (by have := Nat.gcd_le_left q hr0; omega)
    obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd r q := ⟨_, rfl⟩
    rw [← hgdef] at hj
    have hgr : g ≤ r := hgdef ▸ Nat.gcd_le_left q hr0
    have hg : ∀ k, h (k + g) = h k := by
      intro k
      have : h (k + g) = h (k + r * j) := by
        simp only [hhdef]; rw [← hj, Nat.add_mod_mod]
      rw [this, hrj]
    have hx : ∀ x, i ≤ x → x < e → f x = h (x + (q - a % q)) := by
      intro x hx1 hx2
      simp only [hhdef]
      have hk := Nat.mod_lt (x + (q - a % q)) hq
      apply per.mod' hx1 hx2 (by omega) (by omega)
      rw [Nat.add_mod_mod]
      have ha := Nat.mod_add_div a q
      have hamq := Nat.mod_lt a hq
      rw [show a + (x + (q - a % q)) = (x + q) + q * (a / q) by omega,
        Nat.add_mul_mod_self_left, Nat.add_mod_right]
    have perg : Per f i e g := by
      intro t ht hte
      rw [hx t ht (by omega), hx (t + g) (by omega) hte,
        show t + g + (q - a % q) = (t + (q - a % q)) + g by ring, hg]
    apply hqmin g (by omega)
    refine ⟨hgdef ▸ Nat.gcd_pos_of_pos_left q hr0, hgdef ▸ (Nat.gcd_dvd_right r q).trans hqdvd, ?_⟩
    intro t ht hte; exact perg t ht (by omega)
  have hlyn : Lyn b (win f a q) := by
    apply lyn_of_min b _ ?_ ?_
    · intro r hr
      simp only [length_win] at hr
      obtain ⟨a', h1, h2, hrr⟩ := hrot r hr
      rw [hrr]; exact hamin a' (by simp; omega)
    · intro r h1 h2; simp only [length_win] at h2; exact hprim r h1 h2
  exact ⟨Data.mk q e m a b hq hm hlm per he hie hb (by omega) (by omega) (by omega) hlyn⟩


/-! ## From lists to sequences, and the count -/

lemma R_eq (w : List α) (d : α) (i l : ℕ) (h : i + l ≤ w.length) :
    w.take i ++ w.drop (i + l) =
      (List.range (w.length - l)).map (fun k => if k < i then w.getD k d else w.getD (k + l) d) := by
  apply List.ext_getElem (by simp; omega)
  intro k h1 h2
  simp only [List.length_append, List.length_take, List.length_drop] at h1
  rw [List.getElem_append]
  simp only [List.getElem_map, List.getElem_range, List.length_take]
  split_ifs with ha hb hb
  · simp only [List.getElem_take]; rw [List.getD_eq_getElem _ _ (by omega)]
  · exfalso; omega
  · exfalso; omega
  · simp only [List.getElem_drop]
    rw [List.getD_eq_getElem _ _ (by omega)]
    congr 1; omega

lemma result_eq (w : List α) (d : α) {s e l i1 i2 : ℕ}
    (per : Per (fun t => w.getD t d) s e l) (hs : s ≤ i1) (h12 : i1 ≤ i2) (h2 : i2 + 2 * l ≤ e)
    (he : e ≤ w.length) :
    w.take i1 ++ w.drop (i1 + l) = w.take i2 ++ w.drop (i2 + l) := by
  rw [R_eq w d i1 l (by omega), R_eq w d i2 l (by omega)]
  apply List.map_congr_left
  intro k hk
  split_ifs with ha hb hb
  · rfl
  · exfalso; omega
  · exact per k (by omega) (by omega)
  · rfl

lemma step_occ (w : List α) (d : α) {w' : List α} (h : List.SquareStep w w') :
    ∃ i l, Occ (fun t => w.getD t d) w.length i l ∧ w' = w.take i ++ w.drop (i + l) := by
  obtain ⟨u, x, v, hx, rfl, rfl⟩ := h
  have hxl : 0 < x.length := List.length_pos_iff.mpr hx
  refine ⟨u.length, x.length, ⟨hxl, by simp only [List.length_append]; omega, ?_⟩, ?_⟩
  · intro t ht
    have e1 : u ++ x ++ x ++ v = u ++ (x ++ (x ++ v)) := by simp
    have e2 : u ++ x ++ x ++ v = (u ++ x) ++ (x ++ v) := by simp
    simp only
    rw [e1, List.getD_append_right _ _ _ _ (by omega), show u.length + t - u.length = t by omega,
      List.getD_append _ _ _ _ ht, ← List.append_assoc, List.getD_append_right _ _ _ _
        (by simp only [List.length_append]; omega)]
    simp only [List.length_append]
    rw [show u.length + x.length + t - (u.length + x.length) = t by omega,
      List.getD_append _ _ _ _ ht]
  · have e1 : u ++ x ++ x ++ v = u ++ (x ++ x ++ v) := by simp
    have e2 : u ++ x ++ x ++ v = (u ++ x) ++ (x ++ v) := by simp
    rw [e1, List.take_left' rfl, ← e1, e2, List.drop_left' (by simp)]
    simp

/-- the main counting theorem: a nonempty word of length `n` has at most `n - 1`
distinct one-step square reducts -/
theorem outDeg_le (w : List α) (d : α) : List.squareReductOutDeg w ≤ w.length - 1 := by
  classical
  set n := w.length with hn
  set f : ℕ → α := fun t => w.getD t d with hf
  let O : Finset (ℕ × ℕ) := ((Finset.range n) ×ˢ (Finset.range n)).filter
    (fun p => Occ f n p.1 p.2)
  let R : ℕ × ℕ → List α := fun p => w.take p.1 ++ w.drop (p.1 + p.2)
  let Φ : ℕ × ℕ → ℕ := fun p =>
    if h : Occ f n p.1 p.2 then (Classical.choice (exists_data h)).a else 0
  have hsub : {w' : List α | List.SquareStep w w'} ⊆ (O.image R : Set (List α)) := by
    intro w' hw'
    obtain ⟨i, l, ho, rfl⟩ := step_occ w d hw'
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨(i, l), ?_, rfl⟩
    simp only [O, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    obtain ⟨h1, h2, _⟩ := id ho
    exact ⟨⟨by omega, by omega⟩, ho⟩
  have hinj : ∀ p1 ∈ O, ∀ p2 ∈ O, Φ p1 = Φ p2 → R p1 = R p2 := by
    intro p1 hp1 p2 hp2 hΦ
    simp only [O, Finset.mem_filter] at hp1 hp2
    simp only [Φ, hp1.2, hp2.2, dite_true] at hΦ
    set D1 := Classical.choice (exists_data hp1.2)
    set D2 := Classical.choice (exists_data hp2.2)
    obtain ⟨hq, he, hl⟩ := key D1 D2 hΦ
    simp only [R]
    rw [← hl]
    have per1 : Per f p1.1 D1.e p1.2 := by have := D1.per.mul D1.m; rwa [← D1.hl] at this
    have per2 : Per f p2.1 D2.e p2.2 := by have := D2.per.mul D2.m; rwa [← D2.hl] at this
    rw [← he] at per2; rw [← hl] at per2
    have h1 := D1.hie; have h2 := D2.hie; have h3 := D1.he
    rcases le_total p1.1 p2.1 with h12 | h12
    · exact result_eq w d per1 le_rfl h12 (by omega) h3
    · exact (result_eq w d per2 le_rfl h12 (by omega) h3).symm
  have himg : O.image Φ ⊆ (Finset.range n).erase 0 := by
    intro a ha
    simp only [Finset.mem_image] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    simp only [O, Finset.mem_filter] at hp
    simp only [Φ, hp.2, dite_true]
    set D := Classical.choice (exists_data hp.2)
    have h1 := D.ha; have h2 := D.ham; have h3 := D.he
    have h4 : 0 < D.m * D.q := Nat.mul_pos D.hm D.hq
    simp only [Finset.mem_erase, Finset.mem_range]; omega
  calc List.squareReductOutDeg w = {w' : List α | List.SquareStep w w'}.ncard := rfl
    _ ≤ (O.image R : Set (List α)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (O.image R).card := Set.ncard_coe_finset _
    _ = ((O.image (fun p => (Φ p, R p))).image Prod.snd).card := by
        rw [Finset.image_image]; rfl
    _ ≤ (O.image (fun p => (Φ p, R p))).card := Finset.card_image_le
    _ = ((O.image (fun p => (Φ p, R p))).image Prod.fst).card := by
        symm; apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
        obtain ⟨p1, hp1, rfl⟩ := hx
        obtain ⟨p2, hp2, rfl⟩ := hy
        exact Prod.ext hxy (hinj p1 hp1 p2 hp2 hxy)
    _ = (O.image Φ).card := by rw [Finset.image_image]; rfl
    _ ≤ ((Finset.range n).erase 0).card := Finset.card_le_card himg
    _ = n - 1 := by
        rcases Nat.eq_zero_or_pos n with h | h
        · rw [h]; simp
        · rw [Finset.card_erase_of_mem (by simp; omega), Finset.card_range]

/-- every word of length `n` has at most `n` one-step square reducts -/
theorem outDeg_le_length (w : List α) : List.squareReductOutDeg w ≤ w.length := by
  cases w with
  | nil =>
      have hE : {w' : List α | List.SquareStep [] w'} = ∅ := by
        ext w'
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨u, x, v, hx, h, -⟩
        have := congrArg List.length h; simp at this; exact hx (List.eq_nil_of_length_eq_zero (by omega))
      rw [List.squareReductOutDeg, hE, Set.ncard_empty]; simp
  | cons c w => exact (outDeg_le (c :: w) c).trans (Nat.sub_le _ _)

end SqOut

/-- The out-degree conjecture of Grytczuk and Stankiewicz holds. -/
theorem List.maxSquareReductOutDegConjecture_holds : List.MaxSquareReductOutDegConjecture := by
  intro k _ n
  unfold List.maxSquareReductOutDeg
  apply Finset.sup_le
  intro w hw
  simp only [List.wordsOfLength, Finset.mem_image, Finset.mem_univ, true_and] at hw
  obtain ⟨g, rfl⟩ := hw
  have := SqOut.outDeg_le_length (List.ofFn g)
  simpa using this

#print axioms List.maxSquareReductOutDegConjecture_holds
