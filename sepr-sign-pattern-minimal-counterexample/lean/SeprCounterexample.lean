import Mathlib
/-!
# A 5×5 counterexample to the sepr-sequence conjecture for sign patterns

Hogben, Lin, Olesky, van den Driessche, "The sepr-sets of sign patterns",
arXiv:1807.04874, Conjecture 3.8. Definitions follow the paper:

* Def. 1.1: `t_k(B)` is A*, A+, A−, N, S*, S+ or S− according to which signs
  (+, −, 0) occur among the order-k principal minors of `B`.
* The qualitative class `Q(P)` is the set of real matrices whose entries have
  the signs prescribed by `P`.
* Def. 1.2: `SEPR(P)` is the set of sepr-sequences of matrices in `Q(P)`, and
  `P` has a unique sepr-sequence if `SEPR(P)` has exactly one element.
* A sign pattern has a signed determinant if the determinants of all matrices
  in its qualitative class have the same sign.
-/
open Matrix

noncomputable section
set_option linter.constructorNameAsVariable false

/-- Sign pattern of order `n`. -/
abbrev SignPattern (n : ℕ) := Matrix (Fin n) (Fin n) SignType

/-- `B ∈ Q(P)`: every entry of `B` has the sign prescribed by `P`. -/
def InClass {ι : Type*} (P : Matrix ι ι SignType) (B : Matrix ι ι ℝ) : Prop :=
  ∀ i j, SignType.sign (B i j) = P i j

/-- Principal minor `B[α]`. -/
def pminor {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : ℝ :=
  (B.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).det

/-- Principal subpattern `P[α]`. -/
def psub {n : ℕ} (P : SignPattern n) (S : Finset (Fin n)) : Matrix S S SignType :=
  P.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))

inductive Letter | Astar | Apos | Aneg | N | Sstar | Spos | Sneg
  deriving DecidableEq

open Classical in
/-- The `k`-th sepr letter `t_k(B)` (Definition 1.1). -/
def tk {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Letter :=
  let p := ∃ S : Finset (Fin n), S.card = k ∧ 0 < pminor B S
  let m := ∃ S : Finset (Fin n), S.card = k ∧ pminor B S < 0
  let z := ∃ S : Finset (Fin n), S.card = k ∧ pminor B S = 0
  if p ∧ m ∧ ¬z then .Astar else if p ∧ ¬m ∧ ¬z then .Apos
  else if ¬p ∧ m ∧ ¬z then .Aneg else if ¬p ∧ ¬m ∧ z then .N
  else if p ∧ m ∧ z then .Sstar else if p ∧ ¬m ∧ z then .Spos else .Sneg

/-- `sepr(B) = t_1 t_2 ⋯ t_n`. -/
def sepr {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Fin n → Letter := fun k => tk B (k.1 + 1)

/-- `SEPR(P)`. -/
def SEPR {n : ℕ} (P : SignPattern n) : Set (Fin n → Letter) :=
  {s | ∃ B, InClass P B ∧ sepr B = s}

/-- `P[α]` has signed determinant `s`: every matrix in `Q(P[α])` has determinant of sign `s`. -/
def SignedDet {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι SignType) (s : SignType) : Prop :=
  ∀ C : Matrix ι ι ℝ, InClass P C → SignType.sign C.det = s

/-- Condition (2) of Conjecture 3.8 at order `k`. -/
def Cond2At {n : ℕ} (P : SignPattern n) (k : ℕ) : Prop :=
  (∀ S : Finset (Fin n), S.card = k → ∃ s, SignedDet (psub P S) s) ∨
  ((∀ B, InClass P B → tk B k = .Sstar) ∧
    ∃ S₁ S₂ S₃ : Finset (Fin n), S₁.card = k ∧ S₂.card = k ∧ S₃.card = k ∧
      SignedDet (psub P S₁) 1 ∧ SignedDet (psub P S₂) (-1) ∧ SignedDet (psub P S₃) 0)

/-- The pattern. -/
def Q : SignPattern 5 :=
  !![-1, 1, 1, 0, -1;
      1, -1, 0, 0, 0;
     -1, 0, 1, 0, 0;
      0, 0, 0, -1, 0;
      0, -1, 0, -1, 0]

lemma pminor_eq {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (f : Fin k → Fin n)
    (hf : Function.Injective f) (hS : ∀ x, x ∈ S ↔ ∃ i, f i = x) :
    pminor B S = (B.submatrix f f).det := by
  let e : Fin k ≃ S := Equiv.ofBijective (fun i => ⟨f i, (hS _).2 ⟨i, rfl⟩⟩)
    ⟨fun a b h => hf (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨i, hi⟩ := (hS x).1 hx; exact ⟨i, Subtype.ext hi⟩⟩
  have : B.submatrix f f = (B.submatrix (fun i : S => (i : Fin n))
      (fun i : S => (i : Fin n))).submatrix e e := by ext i j; rfl
  rw [this, det_submatrix_equiv_self]; rfl

section facts
variable {B : Matrix (Fin 5) (Fin 5) ℝ} (hB : InClass Q B)
include hB

lemma ent_pos {i j} (h : Q i j = 1) : 0 < B i j := by
  have := hB i j; rw [h] at this; exact sign_eq_one_iff.mp this
lemma ent_neg {i j} (h : Q i j = -1) : B i j < 0 := by
  have := hB i j; rw [h] at this; exact sign_eq_neg_one_iff.mp this
lemma ent_zero {i j} (h : Q i j = 0) : B i j = 0 := by
  have := hB i j; rw [h] at this; exact sign_eq_zero_iff.mp this

end facts

/-- A concrete matrix in `Q(Q)` (all moduli 1). -/
def B0 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-1, 1, 1, 0, -1;
      1, -1, 0, 0, 0;
     -1, 0, 1, 0, 0;
      0, 0, 0, -1, 0;
      0, -1, 0, -1, 0]

/-- Another matrix in `Q(Q)`: entries (1,2),(2,1),(1,3),(3,1) have modulus 1/2. -/
def B1 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-1, 1/2, 1/2, 0, -1;
      1/2, -1, 0, 0, 0;
     -1/2, 0, 1, 0, 0;
      0, 0, 0, -1, 0;
      0, -1, 0, -1, 0]

lemma B0_mem : InClass Q B0 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [Q, B0]
lemma B1_mem : InClass Q B1 := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [Q, B1]

lemma card3 : ∀ S : Finset (Fin 5), S.card = 3 → S = {0,1,2} ∨ S = {0,1,3} ∨ S = {0,1,4} ∨
    S = {0,2,3} ∨ S = {0,2,4} ∨ S = {0,3,4} ∨ S = {1,2,3} ∨ S = {1,2,4} ∨ S = {1,3,4} ∨
    S = {2,3,4} := by decide

lemma m3 (B : Matrix (Fin 5) (Fin 5) ℝ) (a b c : Fin 5) (S : Finset (Fin 5))
    (hf : Function.Injective ![a, b, c]) (hS : ∀ x, x ∈ S ↔ ∃ i, ![a, b, c] i = x) :
    pminor B S = B a a * B b b * B c c - B a a * B b c * B c b - B a b * B b a * B c c
      + B a b * B b c * B c a + B a c * B b a * B c b - B a c * B b b * B c a := by
  rw [pminor_eq B S _ hf hS, det_fin_three]; simp

lemma m2 (B : Matrix (Fin 5) (Fin 5) ℝ) (a b : Fin 5) (S : Finset (Fin 5))
    (hf : Function.Injective ![a, b]) (hS : ∀ x, x ∈ S ↔ ∃ i, ![a, b] i = x) :
    pminor B S = B a a * B b b - B a b * B b a := by
  rw [pminor_eq B S _ hf hS, det_fin_two]; simp

lemma m1 (B : Matrix (Fin 5) (Fin 5) ℝ) (a : Fin 5) : pminor B {a} = B a a := by
  rw [pminor_eq B {a} ![a] (by intro x y _; exact Subsingleton.elim x y) (by intro x; simp [eq_comm])]
  rw [det_fin_one]; simp

/-- The key identity behind order 3: `(-b₃₃)·B[012] + b₂₂·B[013] = b₀₂ b₁₁ b₂₀ b₃₃`. -/
lemma key (B : Matrix (Fin 5) (Fin 5) ℝ) (hB : InClass Q B) :
    -B 3 3 * pminor B {0,1,2} + B 2 2 * pminor B {0,1,3} = B 0 2 * B 1 1 * B 2 0 * B 3 3 := by
  rw [m3 B 0 1 2 _ (by decide) (by decide), m3 B 0 1 3 _ (by decide) (by decide)]
  rw [ent_zero hB (i := 1) (j := 2) rfl, ent_zero hB (i := 2) (j := 1) rfl,
    ent_zero hB (i := 0) (j := 3) rfl, ent_zero hB (i := 3) (j := 0) rfl,
    ent_zero hB (i := 1) (j := 3) rfl, ent_zero hB (i := 3) (j := 1) rfl]
  ring

section minors
variable {B : Matrix (Fin 5) (Fin 5) ℝ} (hB : InClass Q B)
include hB

lemma zs : B 0 3 = 0 ∧ B 1 2 = 0 ∧ B 1 3 = 0 ∧ B 1 4 = 0 ∧ B 2 1 = 0 ∧ B 2 3 = 0 ∧ B 2 4 = 0 ∧
    B 3 0 = 0 ∧ B 3 1 = 0 ∧ B 3 2 = 0 ∧ B 3 4 = 0 ∧ B 4 0 = 0 ∧ B 4 2 = 0 ∧ B 4 4 = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> exact ent_zero hB rfl

lemma p0124 : pminor B {0,1,2,4} = B 0 4 * B 1 0 * B 2 2 * B 4 1 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := zs hB
  rw [pminor_eq B _ ![0,1,2,4] (by decide) (by decide)]
  have : B.submatrix ![0,1,2,4] ![0,1,2,4] = !![B 0 0, B 0 1, B 0 2, B 0 4; B 1 0, B 1 1, B 1 2, B 1 4;
      B 2 0, B 2 1, B 2 2, B 2 4; B 4 0, B 4 1, B 4 2, B 4 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [this]; simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, h2, h4, h5, h7, h12, h13, h14]
  ring

lemma p0134 : pminor B {0,1,3,4} = B 0 4 * B 1 0 * B 3 3 * B 4 1 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := zs hB
  rw [pminor_eq B _ ![0,1,3,4] (by decide) (by decide)]
  have : B.submatrix ![0,1,3,4] ![0,1,3,4] = !![B 0 0, B 0 1, B 0 3, B 0 4; B 1 0, B 1 1, B 1 3, B 1 4;
      B 3 0, B 3 1, B 3 3, B 3 4; B 4 0, B 4 1, B 4 3, B 4 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [this]; simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, h1, h3, h4, h8, h9, h11, h12, h14]
  ring

lemma p0234 : pminor B {0,2,3,4} = 0 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := zs hB
  rw [pminor_eq B _ ![0,2,3,4] (by decide) (by decide)]
  have : B.submatrix ![0,2,3,4] ![0,2,3,4] = !![B 0 0, B 0 2, B 0 3, B 0 4; B 2 0, B 2 2, B 2 3, B 2 4;
      B 3 0, B 3 2, B 3 3, B 3 4; B 4 0, B 4 2, B 4 3, B 4 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [this]; simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, h1, h6, h7, h8, h10, h11, h12, h13, h14]

lemma pfull : pminor B {0,1,2,3,4} = B 0 4 * B 1 0 * B 2 2 * B 3 3 * B 4 1 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := zs hB
  rw [pminor_eq B _ ![0,1,2,3,4] (by decide) (by decide)]
  have : B.submatrix ![0,1,2,3,4] ![0,1,2,3,4] = !![B 0 0, B 0 1, B 0 2, B 0 3, B 0 4;
      B 1 0, B 1 1, B 1 2, B 1 3, B 1 4; B 2 0, B 2 1, B 2 2, B 2 3, B 2 4;
      B 3 0, B 3 1, B 3 2, B 3 3, B 3 4; B 4 0, B 4 1, B 4 2, B 4 3, B 4 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [this]; simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
  ring

end minors

lemma tk_Sstar {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (hp : ∃ S : Finset (Fin n), S.card = k ∧ 0 < pminor B S)
    (hm : ∃ S : Finset (Fin n), S.card = k ∧ pminor B S < 0)
    (hz : ∃ S : Finset (Fin n), S.card = k ∧ pminor B S = 0) : tk B k = .Sstar := by
  unfold tk; simp only [hp, hm, hz]; simp

lemma tk_Aneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (hp : ¬ ∃ S : Finset (Fin n), S.card = k ∧ 0 < pminor B S)
    (hm : ∃ S : Finset (Fin n), S.card = k ∧ pminor B S < 0)
    (hz : ¬ ∃ S : Finset (Fin n), S.card = k ∧ pminor B S = 0) : tk B k = .Aneg := by
  unfold tk; simp only [hp, hm, hz]; simp

set_option maxRecDepth 20000 in
lemma tk5 (B : Matrix (Fin 5) (Fin 5) ℝ) (hB : InClass Q B) : tk B 5 = .Aneg := by
  have b22 : 0 < B 2 2 := ent_pos hB rfl
  have b33 : B 3 3 < 0 := ent_neg hB rfl
  have b04 : B 0 4 < 0 := ent_neg hB rfl
  have b10 : 0 < B 1 0 := ent_pos hB rfl
  have b41 : B 4 1 < 0 := ent_neg hB rfl
  have hS : ∀ S : Finset (Fin 5), S.card = 5 → S = {0,1,2,3,4} := by decide
  have hv : pminor B {0,1,2,3,4} < 0 := by
    rw [pfull hB]
    have h1 := mul_pos_of_neg_of_neg b04 b41
    have h2 := mul_neg_of_pos_of_neg b22 b33
    have h3 := mul_neg_of_pos_of_neg (mul_pos h1 b10) h2
    linarith [show B 0 4 * B 1 0 * B 2 2 * B 3 3 * B 4 1 = B 0 4 * B 4 1 * B 1 0 * (B 2 2 * B 3 3) by ring]
  have np : ¬ ∃ S : Finset (Fin 5), S.card = 5 ∧ 0 < pminor B S := by
    rintro ⟨S, hc, hp⟩; rw [hS S hc] at hp; linarith
  have nz : ¬ ∃ S : Finset (Fin 5), S.card = 5 ∧ pminor B S = 0 := by
    rintro ⟨S, hc, hp⟩; rw [hS S hc] at hp; linarith
  have hm : ∃ S : Finset (Fin 5), S.card = 5 ∧ pminor B S < 0 := by
    refine ⟨{0,1,2,3,4}, ?_, ?_⟩
    · decide
    · exact hv
  exact tk_Aneg B 5 np hm nz

/-- Every matrix in `Q(Q)` has sepr-sequence `S* S* S* S* A−`. -/
theorem sepr_of_mem (B : Matrix (Fin 5) (Fin 5) ℝ) (hB : InClass Q B) :
    sepr B = ![.Sstar, .Sstar, .Sstar, .Sstar, .Aneg] := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := zs hB
  have b00 : B 0 0 < 0 := ent_neg hB rfl
  have b11 : B 1 1 < 0 := ent_neg hB rfl
  have b22 : 0 < B 2 2 := ent_pos hB rfl
  have b33 : B 3 3 < 0 := ent_neg hB rfl
  have b04 : B 0 4 < 0 := ent_neg hB rfl
  have b10 : 0 < B 1 0 := ent_pos hB rfl
  have b41 : B 4 1 < 0 := ent_neg hB rfl
  have b02 : 0 < B 0 2 := ent_pos hB rfl
  have b20 : B 2 0 < 0 := ent_neg hB rfl
  funext k; fin_cases k
  · -- order 1
    apply tk_Sstar
    · exact ⟨{2}, rfl, by rw [m1]; exact b22⟩
    · exact ⟨{0}, rfl, by rw [m1]; exact b00⟩
    · exact ⟨{4}, rfl, by rw [m1]; exact h14⟩
  · -- order 2
    apply tk_Sstar
    · refine ⟨{0,3}, rfl, ?_⟩; rw [m2 B 0 3 _ (by decide) (by decide), h1, h8]; nlinarith
    · refine ⟨{1,2}, rfl, ?_⟩; rw [m2 B 1 2 _ (by decide) (by decide), h2, h5]; nlinarith
    · refine ⟨{0,4}, rfl, ?_⟩; rw [m2 B 0 4 _ (by decide) (by decide), h12, h14]; ring
  · -- order 3
    apply tk_Sstar
    · refine ⟨{1,2,3}, rfl, ?_⟩
      rw [m3 B 1 2 3 _ (by decide) (by decide), h2, h3, h5, h6, h9, h10]
      have := mul_pos (mul_pos_of_neg_of_neg b11 b33) b22; nlinarith
    · by_contra hneg
      simp only [not_exists, not_and, not_lt] at hneg
      have e1 := hneg {0,1,2} rfl
      have e2 := hneg {0,1,3} rfl
      have k := key B hB
      have : 0 < B 0 2 * B 1 1 * B 2 0 * B 3 3 := by
        have := mul_pos (mul_pos_of_neg_of_neg b11 b20) b02
        nlinarith
      have : B 0 2 * B 1 1 * B 2 0 * B 3 3 < 0 := by
        have := mul_pos_of_neg_of_neg b20 b33
        have : B 0 2 * B 1 1 < 0 := mul_neg_of_pos_of_neg b02 b11
        nlinarith [mul_neg_of_neg_of_pos this (mul_pos_of_neg_of_neg b20 b33)]
      linarith
    · refine ⟨{0,2,4}, rfl, ?_⟩
      rw [m3 B 0 2 4 _ (by decide) (by decide), h7, h12, h13, h14]; ring
  · -- order 4
    apply tk_Sstar
    · refine ⟨{0,1,2,4}, rfl, ?_⟩; rw [p0124 hB]
      have := mul_pos (mul_pos_of_neg_of_neg b04 b41) (mul_pos b10 b22); nlinarith
    · refine ⟨{0,1,3,4}, rfl, ?_⟩; rw [p0134 hB]
      have := mul_pos_of_neg_of_neg b04 b41
      have := mul_neg_of_pos_of_neg b10 b33; nlinarith
    · exact ⟨{0,2,3,4}, rfl, p0234 hB⟩
  · exact tk5 B hB

/-- (1) of Conjecture 3.8 holds for `Q`: `SEPR(Q)` has exactly one element. -/
theorem Q_unique_sepr : SEPR Q = {![.Sstar, .Sstar, .Sstar, .Sstar, .Aneg]} := by
  ext s; constructor
  · rintro ⟨B, hB, rfl⟩; exact sepr_of_mem B hB
  · intro hs; exact ⟨B0, B0_mem, (sepr_of_mem B0 B0_mem).trans hs.symm⟩

lemma class_sub {B : Matrix (Fin 5) (Fin 5) ℝ} (hB : InClass Q B) (S : Finset (Fin 5)) :
    InClass (psub Q S) (B.submatrix (fun i : S => (i : Fin 5)) (fun i : S => (i : Fin 5))) :=
  fun i j => hB i j

/-- `Q[{1,2,3}]` (0-indexed `{0,1,2}`) is ambiguous: no signed determinant. -/
lemma amb012 : ∀ s, ¬ SignedDet (psub Q {0,1,2}) s := by
  intro s h
  have h0 := h _ (class_sub B0_mem {0,1,2})
  have h1 := h _ (class_sub B1_mem {0,1,2})
  change SignType.sign (pminor B0 {0,1,2}) = s at h0
  change SignType.sign (pminor B1 {0,1,2}) = s at h1
  rw [m3 B0 0 1 2 _ (by decide) (by decide)] at h0
  rw [m3 B1 0 1 2 _ (by decide) (by decide)] at h1
  norm_num [B0, B1] at h0 h1
  rw [← h0] at h1; simp at h1

set_option maxRecDepth 20000 in
/-- No 3×3 principal subpattern of `Q` has signed determinant `−`. -/
lemma no_neg3 : ∀ S : Finset (Fin 5), S.card = 3 → ¬ SignedDet (psub Q S) (-1) := by
  intro S hS h
  rcases card3 S hS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h1 := h _ (class_sub B1_mem {0,1,2})
    change SignType.sign (pminor B1 {0,1,2}) = -1 at h1
    rw [m3 B1 0 1 2 _ (by decide) (by decide)] at h1; norm_num [B1] at h1
  · have h0 := h _ (class_sub B0_mem {0,1,3})
    change SignType.sign (pminor B0 {0,1,3}) = -1 at h0
    rw [m3 B0 0 1 3 _ (by decide) (by decide)] at h0; norm_num [B0] at h0
  · have h0 := h _ (class_sub B0_mem {0,1,4})
    change SignType.sign (pminor B0 {0,1,4}) = -1 at h0
    rw [m3 B0 0 1 4 _ (by decide) (by decide)] at h0; norm_num [B0] at h0
  · have h0 := h _ (class_sub B0_mem {0,2,3})
    change SignType.sign (pminor B0 {0,2,3}) = -1 at h0
    rw [m3 B0 0 2 3 _ (by decide) (by decide)] at h0; norm_num [B0] at h0
  · have h0 := h _ (class_sub B0_mem {0,2,4})
    change SignType.sign (pminor B0 {0,2,4}) = -1 at h0
    rw [m3 B0 0 2 4 _ (by decide) (by decide)] at h0; norm_num [B0] at h0
  · have h0 := h _ (class_sub B0_mem {0,3,4})
    change SignType.sign (pminor B0 {0,3,4}) = -1 at h0
    rw [m3 B0 0 3 4 _ (by decide) (by decide)] at h0; norm_num [B0] at h0
  · have h0 := h _ (class_sub B0_mem {1,2,3})
    change SignType.sign (pminor B0 {1,2,3}) = -1 at h0
    rw [m3 B0 1 2 3 _ (by decide) (by decide)] at h0; norm_num [B0] at h0
  · have h0 := h _ (class_sub B0_mem {1,2,4})
    change SignType.sign (pminor B0 {1,2,4}) = -1 at h0
    rw [m3 B0 1 2 4 _ (by decide) (by decide)] at h0; norm_num [B0] at h0
  · have h0 := h _ (class_sub B0_mem {1,3,4})
    change SignType.sign (pminor B0 {1,3,4}) = -1 at h0
    rw [m3 B0 1 3 4 _ (by decide) (by decide)] at h0; norm_num [B0] at h0
  · have h0 := h _ (class_sub B0_mem {2,3,4})
    change SignType.sign (pminor B0 {2,3,4}) = -1 at h0
    rw [m3 B0 2 3 4 _ (by decide) (by decide)] at h0; norm_num [B0] at h0

/-- (2) of Conjecture 3.8 fails for `Q` at order 3. -/
theorem Q_not_cond2 : ¬ Cond2At Q 3 := by
  rintro (h | ⟨_, S₁, S₂, S₃, _, h2, _, _, hneg, _⟩)
  · obtain ⟨s, hs⟩ := h {0,1,2} rfl; exact amb012 s hs
  · exact no_neg3 S₂ h2 hneg

/-- **Conjecture 3.8 of Hogben–Lin–Olesky–van den Driessche fails for the 5×5 pattern `Q`:**
`Q` has a unique sepr-sequence, but condition (2) fails at order 3. -/
theorem conjecture_3_8_fails :
    (∃ s, SEPR Q = {s}) ∧ ¬ (∀ k, 1 ≤ k → k ≤ 5 → Cond2At Q k) :=
  ⟨⟨_, Q_unique_sepr⟩, fun h => Q_not_cond2 (h 3 (by norm_num) (by norm_num))⟩
