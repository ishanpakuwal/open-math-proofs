import Mathlib

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open Finset

namespace KM

/-! ## Mixing coefficients of a random vector `(X_1,…,X_n)` with values in `Bool`

`Ω` is a finite sample space with weights `P`, `X m : Ω → Bool` the coordinates
(`m : Fin n`, 0-indexed: the paper's `X_i` is `X ⟨i-1, _⟩`). Events are predicates on `Ω`.
Conditional probabilities are ratios of finite sums (`x / 0 = 0` in Lean; in the model below
every conditioning event has positive probability). -/

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

open scoped Classical

noncomputable def pr (P : Ω → ℝ) (B : Ω → Prop) : ℝ := ∑ ω, if B ω then P ω else 0

noncomputable def cnd (P : Ω → ℝ) (B A : Ω → Prop) : ℝ := pr P (fun ω => B ω ∧ A ω) / pr P A

/-- `B` is determined by the coordinates in `S`. -/
def Det (X : Fin n → Ω → Bool) (S : Set (Fin n)) (B : Ω → Prop) : Prop :=
  ∀ ω ω', (∀ m ∈ S, X m ω = X m ω') → (B ω ↔ B ω')

/-- The values whose supremum is the φ-mixing coefficient `φ_k`:
`|P(B | A) - P(B)|` with `A ∈ σ(X_1..X_i)`, `P(A) > 0`, `B ∈ σ(X_{i+k}..X_n)`. -/
def phiSet (P : Ω → ℝ) (X : Fin n → Ω → Bool) (k : ℕ) : Set ℝ :=
  {r | ∃ i : ℕ, 1 ≤ i ∧ i + k ≤ n ∧ ∃ A B : Ω → Prop,
    Det X {m | m.val < i} A ∧ 0 < pr P A ∧ Det X {m | i + k - 1 ≤ m.val} B ∧
    r = |cnd P B A - pr P B|}

noncomputable def phi (P : Ω → ℝ) (X : Fin n → Ω → Bool) (k : ℕ) : ℝ := sSup (phiSet P X k)

/-- The cylinder `{X_1^{i-1} = y, X_i = w}`. -/
def cyl (X : Fin n → Ω → Bool) (i : ℕ) (y : Fin n → Bool) (w : Bool) (ω : Ω) : Prop :=
  ∀ m : Fin n, (m.val < i - 1 → X m ω = y m) ∧ (m.val = i - 1 → X m ω = w)

/-- The values whose supremum is `η̄_ij`: `|P(B | X_1^i = y w) - P(B | X_1^i = y w')|` with
`B ∈ σ(X_j..X_n)` (total variation = supremum over events). -/
def etaSet (P : Ω → ℝ) (X : Fin n → Ω → Bool) (i j : ℕ) : Set ℝ :=
  {r | ∃ (y : Fin n → Bool) (w w' : Bool) (B : Ω → Prop), Det X {m | j - 1 ≤ m.val} B ∧
    r = |cnd P B (cyl X i y w) - cnd P B (cyl X i y w')|}

noncomputable def eta (P : Ω → ℝ) (X : Fin n → Ω → Bool) (i j : ℕ) : ℝ :=
  sSup (etaSet P X i j)

/-! ### basic facts -/

lemma pr_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (B : Ω → Prop) : 0 ≤ pr P B :=
  Finset.sum_nonneg fun ω _ => by split_ifs; exacts [hP ω, le_rfl]

lemma pr_mono {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {B C : Ω → Prop} (h : ∀ ω, B ω → C ω) :
    pr P B ≤ pr P C :=
  Finset.sum_le_sum fun ω _ => by
    by_cases hB : B ω
    · simp [hB, h ω hB]
    · simp only [hB, ite_false]; split_ifs; exacts [hP ω, le_rfl]

lemma pr_le_one {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) (B : Ω → Prop) :
    pr P B ≤ 1 := by
  rw [← h1]; exact Finset.sum_le_sum fun ω _ => by split_ifs; exacts [le_rfl, hP ω]

lemma cnd_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (B A : Ω → Prop) : 0 ≤ cnd P B A :=
  div_nonneg (pr_nonneg hP _) (pr_nonneg hP _)

lemma cnd_le_one {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (B A : Ω → Prop) : cnd P B A ≤ 1 := by
  unfold cnd
  rcases (pr_nonneg hP A).eq_or_lt with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · rw [div_le_one h]; exact pr_mono hP fun ω h => h.2

lemma phiSet_bdd {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) (X : Fin n → Ω → Bool)
    (k : ℕ) : BddAbove (phiSet P X k) := by
  refine ⟨1, ?_⟩
  rintro r ⟨i, -, -, A, B, -, -, -, rfl⟩
  have := cnd_nonneg hP B A; have := cnd_le_one hP B A
  have := pr_nonneg hP B; have := pr_le_one hP h1 B
  rw [abs_le]; constructor <;> linarith

lemma etaSet_nonempty (P : Ω → ℝ) (X : Fin n → Ω → Bool) (i j : ℕ) :
    (etaSet P X i j).Nonempty :=
  ⟨_, fun _ => false, true, true, fun _ => True, fun _ _ _ => Iff.rfl, rfl⟩

lemma eta_le {P : Ω → ℝ} {X : Fin n → Ω → Bool} {i j : ℕ} {c : ℝ}
    (h : ∀ y w w' (B : Ω → Prop), Det X {m | j - 1 ≤ m.val} B →
      |cnd P B (cyl X i y w) - cnd P B (cyl X i y w')| ≤ c) : eta P X i j ≤ c := by
  apply csSup_le (etaSet_nonempty P X i j)
  rintro r ⟨y, w, w', B, hB, rfl⟩
  exact h y w w' B hB

lemma le_phi {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1) {X : Fin n → Ω → Bool}
    {k i : ℕ} (hi : 1 ≤ i) (hik : i + k ≤ n) {A B : Ω → Prop} (hA : Det X {m | m.val < i} A)
    (hApos : 0 < pr P A) (hB : Det X {m | i + k - 1 ≤ m.val} B) :
    |cnd P B A - pr P B| ≤ phi P X k :=
  le_csSup (phiSet_bdd hP h1 X k) ⟨i, hi, hik, A, B, hA, hApos, hB, rfl⟩

/-! ## Product Bernoulli laws on `Fin L → Bool` -/

noncomputable def bq (p : ℝ) (x : Bool) : ℝ := if x then p else 1 - p

noncomputable def Q {L : ℕ} (p : ℝ) (v : Fin L → Bool) : ℝ := ∏ m, bq p (v m)

noncomputable def ind (x : Bool) : ℝ := if x then 1 else 0

lemma bq_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (x : Bool) : 0 < bq p x := by
  cases x <;> simp [bq] <;> linarith

lemma Q_pos {L : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (v : Fin L → Bool) : 0 < Q p v :=
  Finset.prod_pos fun _ _ => bq_pos h0 h1 _

lemma sum_prod_eq {L : ℕ} (h : Fin L → Bool → ℝ) :
    ∑ v : Fin L → Bool, ∏ m, h m (v m) = ∏ m, ∑ x, h m x :=
  (Fintype.prod_sum h).symm

lemma sum_Q {L : ℕ} (p : ℝ) : ∑ v : Fin L → Bool, Q p v = 1 := by
  unfold Q; rw [sum_prod_eq]; simp [bq]

lemma chi_sq {L : ℕ} (p p' : ℝ) :
    ∑ v : Fin L → Bool, Q p v ^ 2 / Q p' v = (p ^ 2 / p' + (1 - p) ^ 2 / (1 - p')) ^ L := by
  have : ∀ v : Fin L → Bool, Q p v ^ 2 / Q p' v = ∏ m, (bq p (v m) ^ 2 / bq p' (v m)) := by
    intro v; unfold Q; rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  simp_rw [this]
  rw [show (∑ v : Fin L → Bool, ∏ m, bq p (v m) ^ 2 / bq p' (v m)) =
      ∏ _m : Fin L, ∑ x, bq p x ^ 2 / bq p' x from sum_prod_eq (fun _ x => bq p x ^ 2 / bq p' x)]
  simp [bq, Finset.prod_const, add_comm]

/-- Second moment of a centred Bernoulli sum. -/
lemma second_moment {L : ℕ} (p : ℝ) (T : Finset (Fin L)) :
    ∑ v : Fin L → Bool, Q p v * (∑ m ∈ T, (ind (v m) - p)) ^ 2 = T.card * (p * (1 - p)) := by
  have key : ∀ m m' : Fin L, ∑ v : Fin L → Bool, Q p v * ((ind (v m) - p) * (ind (v m') - p))
      = if m = m' then p * (1 - p) else 0 := by
    intro m m'
    have hprod : ∀ v : Fin L → Bool, Q p v * ((ind (v m) - p) * (ind (v m') - p)) =
        ∏ l, (bq p (v l) * (if l = m then ind (v l) - p else 1) *
          (if l = m' then ind (v l) - p else 1)) := by
      intro v
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq' univ m,
        Finset.prod_ite_eq' univ m']
      simp [Q, mul_assoc]
    simp_rw [hprod]
    rw [sum_prod_eq (fun l x => bq p x * (if l = m then ind x - p else 1) *
          (if l = m' then ind x - p else 1))]
    by_cases hmm : m = m'
    · subst hmm
      rw [ite_eq_left rfl, Finset.prod_eq_single m]
      · simp [bq, ind]; ring
      · intro l _ hl; simp [hl, bq]
      · simp
    · rw [ite_eq_right hmm]
      apply Finset.prod_eq_zero (mem_univ m)
      simp [hmm, bq, ind]; ring
  have hexp : ∀ v : Fin L → Bool, Q p v * (∑ m ∈ T, (ind (v m) - p)) ^ 2 =
      ∑ m ∈ T, ∑ m' ∈ T, Q p v * ((ind (v m) - p) * (ind (v m') - p)) := by
    intro v; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := univ) (t := T)]
  simp_rw [key]
  simp [Finset.sum_ite_eq]

/-- Chebyshev for a Bernoulli sum. -/
lemma chebyshev {L : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (T : Finset (Fin L)) {t : ℝ}
    (ht : 0 < t) :
    ∑ v : Fin L → Bool, (if t ≤ |∑ m ∈ T, (ind (v m) - p)| then Q p v else 0)
      ≤ T.card * (p * (1 - p)) / t ^ 2 := by
  rw [← second_moment p T, le_div_iff₀ (by positivity), Finset.sum_mul]
  apply Finset.sum_le_sum; intro v _
  have hQ : 0 ≤ Q p v := Finset.prod_nonneg fun m _ => by
    cases v m <;> simp [bq] <;> linarith
  split_ifs with h
  · have : t ^ 2 ≤ (∑ m ∈ T, (ind (v m) - p)) ^ 2 := by
      rw [← sq_abs (∑ m ∈ T, _)]; exact pow_le_pow_left₀ ht.le h 2
    nlinarith
  · simp only [zero_mul]; exact mul_nonneg hQ (sq_nonneg _)

/-- Total variation between product Bernoulli laws via `χ²` (Cauchy–Schwarz). -/
lemma l1_sq_le {L : ℕ} {p p' : ℝ} (h0 : 0 < p') (h1 : p' < 1) :
    (∑ v : Fin L → Bool, |Q p v - Q p' v|) ^ 2 ≤
      (p ^ 2 / p' + (1 - p) ^ 2 / (1 - p')) ^ L - 1 := by
  have hQ := fun v => Q_pos (L := L) h0 h1 v
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun v : Fin L → Bool => |Q p v - Q p' v| / Real.sqrt (Q p' v))
    (fun v => Real.sqrt (Q p' v))
  have e1 : ∀ v : Fin L → Bool, |Q p v - Q p' v| / Real.sqrt (Q p' v) * Real.sqrt (Q p' v)
      = |Q p v - Q p' v| := fun v => div_mul_cancel₀ _ (Real.sqrt_pos.2 (hQ v)).ne'
  have e2 : ∀ v : Fin L → Bool, (|Q p v - Q p' v| / Real.sqrt (Q p' v)) ^ 2
      = Q p v ^ 2 / Q p' v - 2 * Q p v + Q p' v := by
    intro v
    rw [div_pow, sq_abs, Real.sq_sqrt (hQ v).le]
    have hne := (hQ v).ne'
    rw [sub_sq, add_div, sub_div, mul_div_assoc, show (Q p' v) ^ 2 / Q p' v = Q p' v by
      field_simp, show 2 * Q p v * (Q p' v / Q p' v) = 2 * Q p v by rw [div_self hne, mul_one]]
  have e3 : ∀ v : Fin L → Bool, Real.sqrt (Q p' v) ^ 2 = Q p' v :=
    fun v => Real.sq_sqrt (hQ v).le
  simp only [e1, e2, e3] at hcs
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Q, sum_Q,
    chi_sq] at hcs
  linarith

lemma coord_chi {p p' : ℝ} (h0 : 1 / 4 ≤ p') (h1 : p' ≤ 3 / 4) :
    p ^ 2 / p' + (1 - p) ^ 2 / (1 - p') ≤ 1 + 16 / 3 * (p - p') ^ 2 := by
  have hp' : 0 < p' := by linarith
  have hq' : 0 < 1 - p' := by linarith
  have e : p ^ 2 / p' + (1 - p) ^ 2 / (1 - p') = 1 + (p - p') ^ 2 / (p' * (1 - p')) := by
    field_simp; ring
  rw [e]
  have hden : 3 / 16 ≤ p' * (1 - p') := by nlinarith
  have : (p - p') ^ 2 / (p' * (1 - p')) ≤ (p - p') ^ 2 / (3 / 16) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden
  linarith [show (p - p') ^ 2 / (3 / 16) = 16 / 3 * (p - p') ^ 2 by ring]

/-- The `ℓ¹` distance between two product Bernoulli laws with close parameters. -/
lemma l1_bound {L : ℕ} {p p' d : ℝ} (h0 : 1 / 4 ≤ p') (h1 : p' ≤ 3 / 4) (hd : |p - p'| ≤ d)
    (hsmall : L * (16 / 3 * d ^ 2) ≤ 1) :
    (∑ v : Fin L → Bool, |Q p v - Q p' v|) ^ 2 ≤ 2 * (L * (16 / 3 * d ^ 2)) := by
  refine (l1_sq_le (by linarith) (by linarith)).trans ?_
  have hx : 0 ≤ 16 / 3 * (p - p') ^ 2 := by positivity
  have hxd : 16 / 3 * (p - p') ^ 2 ≤ 16 / 3 * d ^ 2 := by
    have : (p - p') ^ 2 ≤ d ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    linarith
  have step1 : (p ^ 2 / p' + (1 - p) ^ 2 / (1 - p')) ^ L ≤ (1 + 16 / 3 * d ^ 2) ^ L := by
    apply pow_le_pow_left₀
    · have a1 : 0 ≤ p ^ 2 / p' := div_nonneg (sq_nonneg _) (by linarith)
      have a2 : 0 ≤ (1 - p) ^ 2 / (1 - p') := div_nonneg (sq_nonneg _) (by linarith)
      linarith
    · linarith [coord_chi (p := p) h0 h1]
  have step2 : (1 + 16 / 3 * d ^ 2) ^ L ≤ Real.exp (L * (16 / 3 * d ^ 2)) := by
    rw [Real.exp_nat_mul]  -- exp (L * x) = exp x ^ L
    apply pow_le_pow_left₀ (by positivity)
    linarith [Real.add_one_le_exp (16 / 3 * d ^ 2)]
  have hy0 : 0 ≤ (L : ℝ) * (16 / 3 * d ^ 2) := by positivity
  have step3 := Real.abs_exp_sub_one_le (x := (L : ℝ) * (16 / 3 * d ^ 2))
    (by rw [abs_of_nonneg hy0]; exact hsmall)
  rw [abs_of_nonneg hy0] at step3
  have := (abs_le.1 step3).2
  linarith

/-! ## General flip lemmas -/

lemma pr_flip {P : Ω → ℝ} {F : Ω → Ω} (hF : Function.Involutive F) {A A' : Ω → Prop}
    (hA : ∀ ω, A' (F ω) ↔ A ω) :
    pr P A' = ∑ ω, if A ω then P (F ω) else 0 := by
  unfold pr
  rw [← Equiv.sum_comp (hF.toPerm F)]
  apply Finset.sum_congr rfl; intro ω _
  simp only [Function.Involutive.coe_toPerm]
  by_cases h : A ω <;> simp [h, hA]

/-! ## The model -/

abbrev Om (a b : ℕ) := (Fin a → Bool) × (Fin b → Bool)

def XX (a b : ℕ) (m : Fin (a + b)) (ω : Om a b) : Bool :=
  if h : m.val < a then ω.1 ⟨m.val, h⟩ else ω.2 ⟨m.val - a, by omega⟩

/-- Flip the global coordinate `c`. -/
def Fl {a b : ℕ} (c : Fin (a + b)) (ω : Om a b) : Om a b :=
  if h : c.val < a then (Function.update ω.1 ⟨c.val, h⟩ (!ω.1 ⟨c.val, h⟩), ω.2)
  else (ω.1, Function.update ω.2 ⟨c.val - a, by omega⟩ (!ω.2 ⟨c.val - a, by omega⟩))

lemma XX_Fl {a b : ℕ} (c m : Fin (a + b)) (ω : Om a b) :
    XX a b m (Fl c ω) = if m = c then !XX a b m ω else XX a b m ω := by
  unfold XX Fl
  by_cases hc : c.val < a <;> by_cases hm : m.val < a <;> simp only [hc, hm, dite_true, dite_false]
  · by_cases hmc : m = c
    · subst hmc; simp
    · have : (⟨m.val, hm⟩ : Fin a) ≠ ⟨c.val, hc⟩ := fun h => hmc (Fin.ext (by simpa using h))
      simp [Function.update_of_ne this, hmc]
  · have hmc : m ≠ c := fun h => hm (h ▸ hc)
    simp [hmc]
  · have hmc : m ≠ c := fun h => hc (h ▸ hm)
    simp [hmc]
  · by_cases hmc : m = c
    · subst hmc; simp
    · have : (⟨m.val - a, by omega⟩ : Fin b) ≠ ⟨c.val - a, by omega⟩ := by
        intro h; apply hmc; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
      simp [Function.update_of_ne this, hmc]

lemma Fl_invol {a b : ℕ} (c : Fin (a + b)) : Function.Involutive (Fl (a := a) (b := b) c) := by
  intro ω
  unfold Fl
  by_cases hc : c.val < a
  · simp only [hc, dite_true]
    ext m <;> simp only
    · by_cases hm : m = ⟨c.val, hc⟩
      · subst hm; simp
      · simp [Function.update_of_ne hm]
  · simp only [hc, dite_false]
    ext m <;> simp only
    · by_cases hm : m = ⟨c.val - a, by omega⟩
      · subst hm; simp
      · simp [Function.update_of_ne hm]

lemma XX_lt {a b : ℕ} (m : Fin (a + b)) (h : m.val < a) (ω : Om a b) :
    XX a b m ω = ω.1 ⟨m.val, h⟩ := by simp [XX, h]

lemma XX_ge {a b : ℕ} (m : Fin (a + b)) (h : ¬ m.val < a) (ω : Om a b) :
    XX a b m ω = ω.2 ⟨m.val - a, by omega⟩ := by simp [XX, h]

/-- An event determined by the first `a` coordinates depends on `ω.1` only. -/
lemma det_fst {a b : ℕ} {A : Om a b → Prop} {S : Set (Fin (a + b))} (hS : ∀ m ∈ S, m.val < a)
    (hA : Det (XX a b) S A) (ω ω' : Om a b) (h : ω.1 = ω'.1) : A ω ↔ A ω' :=
  hA ω ω' fun m hm => by rw [XX_lt m (hS m hm), XX_lt m (hS m hm), h]

noncomputable def Ssum {a : ℕ} (u : Fin a → Bool) : ℝ := ∑ m, ind (u m)

noncomputable def pp (a : ℕ) (γ : ℝ) (s : ℝ) : ℝ := 1 / 2 + γ * (s - a / 2) / a

noncomputable def PP (a b : ℕ) (γ : ℝ) (ω : Om a b) : ℝ :=
  (1 / 2) ^ a * Q (pp a γ (Ssum ω.1)) ω.2

lemma ind_nonneg (x : Bool) : 0 ≤ ind x := by cases x <;> simp [ind]
lemma ind_le_one (x : Bool) : ind x ≤ 1 := by cases x <;> simp [ind]

lemma Ssum_bounds {a : ℕ} (u : Fin a → Bool) : 0 ≤ Ssum u ∧ Ssum u ≤ a := by
  constructor
  · exact Finset.sum_nonneg fun m _ => ind_nonneg _
  · calc Ssum u ≤ ∑ _m : Fin a, (1 : ℝ) := Finset.sum_le_sum fun m _ => ind_le_one _
      _ = a := by simp

lemma pp_bounds {a : ℕ} (ha : 0 < a) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) (u : Fin a → Bool) :
    1 / 4 ≤ pp a γ (Ssum u) ∧ pp a γ (Ssum u) ≤ 3 / 4 := by
  obtain ⟨h0, h1⟩ := Ssum_bounds u
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hx : |(Ssum u - a / 2) / a| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos ha', div_le_iff₀ ha', abs_le]; constructor <;> linarith
  have : |γ * ((Ssum u - a / 2) / a)| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hγ0]
    nlinarith [abs_nonneg ((Ssum u - a / 2) / a)]
  rw [abs_le] at this
  unfold pp
  rw [mul_div_assoc]
  constructor <;> linarith [this.1, this.2]

lemma Ssum_diff {a : ℕ} (u u' : Fin a → Bool) (c : Fin a) (h : ∀ m, m ≠ c → u m = u' m) :
    Ssum u - Ssum u' = ind (u c) - ind (u' c) := by
  unfold Ssum
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c]
  · intro m _ hm; rw [h m hm, sub_self]
  · simp

lemma pp_diff {a : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (u u' : Fin a → Bool) (c : Fin a)
    (h : ∀ m, m ≠ c → u m = u' m) :
    |pp a γ (Ssum u) - pp a γ (Ssum u')| ≤ γ / a := by
  have hd := Ssum_diff u u' c h
  have h1 : |Ssum u - Ssum u'| ≤ 1 := by
    rw [hd]; have := ind_nonneg (u c); have := ind_le_one (u c)
    have := ind_nonneg (u' c); have := ind_le_one (u' c)
    rw [abs_le]; constructor <;> linarith
  have e : pp a γ (Ssum u) - pp a γ (Ssum u') = γ / a * (Ssum u - Ssum u') := by
    unfold pp; ring
  rw [e, abs_mul]
  have : 0 ≤ γ / a := div_nonneg hγ0 (Nat.cast_nonneg a)
  rw [abs_of_nonneg this]
  nlinarith

/-- Marginal of the first block: uniform. -/
lemma sum_PP_fst {a b : ℕ} (γ : ℝ) (f : (Fin a → Bool) → ℝ) :
    ∑ ω : Om a b, f ω.1 * PP a b γ ω = (1 / 2) ^ a * ∑ u, f u := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _
  simp only [PP]
  rw [show (∑ v : Fin b → Bool, f u * ((1 / 2) ^ a * Q (pp a γ (Ssum u)) v)) =
      f u * (1 / 2) ^ a * ∑ v : Fin b → Bool, Q (pp a γ (Ssum u)) v by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring, sum_Q]
  ring

lemma PP_nonneg {a b : ℕ} (ha : 0 < a) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) (ω : Om a b) :
    0 ≤ PP a b γ ω := by
  obtain ⟨h0, h1⟩ := pp_bounds ha hγ0 hγ ω.1
  exact mul_nonneg (by positivity) (Q_pos (by linarith) (by linarith) _).le

lemma PP_pos {a b : ℕ} (ha : 0 < a) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) (ω : Om a b) :
    0 < PP a b γ ω := by
  obtain ⟨h0, h1⟩ := pp_bounds ha hγ0 hγ ω.1
  exact mul_pos (by positivity) (Q_pos (by linarith) (by linarith) _)

lemma PP_sum {a b : ℕ} (γ : ℝ) : ∑ ω : Om a b, PP a b γ ω = 1 := by
  have := sum_PP_fst (a := a) (b := b) γ (fun _ => 1)
  simp only [one_mul] at this
  rw [this]; simp [Fintype.card_fun, Fintype.card_bool]

/-! ## The η̄ bounds -/

lemma ite_cl {p : Prop} [h : Decidable p] (x y : ℝ) :
    @ite _ p (Classical.propDecidable p) x y = @ite _ p h x y := by
  by_cases hp : p <;> simp [hp]

lemma sum_fst_gen {a b : ℕ} (f : (Fin a → Bool) → ℝ) (h : (Fin a → Bool) → (Fin b → Bool) → ℝ) :
    ∑ ω : Om a b, f ω.1 * h ω.1 ω.2 = ∑ u, f u * ∑ v, h u v := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]

lemma cyl_Fl {a b : ℕ} (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ a + b) (y : Fin (a + b) → Bool) (w : Bool)
    (ω : Om a b) :
    cyl (XX a b) i y (!w) (Fl ⟨i - 1, by omega⟩ ω) ↔ cyl (XX a b) i y w ω := by
  unfold cyl
  apply forall_congr'; intro m
  rw [XX_Fl]
  by_cases hm : m = ⟨i - 1, by omega⟩
  · subst hm; simp
  · have hm' : m.val ≠ i - 1 := fun h => hm (Fin.ext h)
    simp [hm, hm']

lemma B_Fl {a b : ℕ} (i j : ℕ) (hi : 1 ≤ i) (hin : i ≤ a + b) (hij : i < j) {B : Om a b → Prop}
    (hB : Det (XX a b) {m | j - 1 ≤ m.val} B) (ω : Om a b) :
    B (Fl ⟨i - 1, by omega⟩ ω) ↔ B ω := by
  apply hB
  intro m hm
  have : m ≠ ⟨i - 1, by omega⟩ := by
    intro h; subst h; simp at hm; omega
  rw [XX_Fl]; simp [this]

lemma cnd_eq_of_w {P : Ω → ℝ} {X : Fin n → Ω → Bool} {i : ℕ} {y : Fin n → Bool} {w w' : Bool}
    {B : Ω → Prop} (h : w = w') : |cnd P B (cyl X i y w) - cnd P B (cyl X i y w')| = 0 := by
  subst h; simp

/-- Rows `i ≤ a`. -/
lemma eta_first {a b : ℕ} (ha : 0 < a) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) {D : ℝ}
    (hD : ∀ u u' : Fin a → Bool, ∀ c : Fin a, (∀ m, m ≠ c → u m = u' m) →
      ∑ v : Fin b → Bool, |Q (pp a γ (Ssum u)) v - Q (pp a γ (Ssum u')) v| ≤ D)
    (i j : ℕ) (hi : 1 ≤ i) (hia : i ≤ a) (hij : i < j) :
    eta (PP a b γ) (XX a b) i j ≤ D := by
  have hD0 : 0 ≤ D := by
    refine le_trans ?_ (hD (fun _ => false) (fun _ => false) ⟨0, ha⟩ (fun _ _ => rfl))
    exact Finset.sum_nonneg fun v _ => abs_nonneg _
  apply eta_le
  intro y w w' B hB
  by_cases hww : w = w'
  · rw [cnd_eq_of_w hww]; exact hD0
  have hw' : w' = !w := by cases w <;> cases w' <;> simp_all
  subst hw'
  set P := PP a b γ
  set A := cyl (XX a b) i y w
  set A' := cyl (XX a b) i y (!w)
  have hin : i ≤ a + b := by omega
  set c : Fin (a + b) := ⟨i - 1, by omega⟩
  have hc : c.val < a := by simp [c]; omega
  set F := Fl (a := a) (b := b) c
  set g : (Fin a → Bool) → (Fin a → Bool) := fun u => Function.update u ⟨c.val, hc⟩ (!u ⟨c.val, hc⟩)
  have hF : ∀ ω, F ω = (g ω.1, ω.2) := fun ω => by simp [F, Fl, hc, g]
  have hAF : ∀ ω, A' (F ω) ↔ A ω := cyl_Fl i hi hin y w
  have hBF : ∀ ω, B (F ω) ↔ B ω := B_Fl i j hi hin hij hB
  -- A depends only on ω.1
  have hAdet : Det (XX a b) {m | m.val < i} A := by
    intro ω ω' h
    unfold A cyl
    apply forall_congr'; intro m
    by_cases hm : m.val < i
    · rw [h m hm]
    · constructor <;> intro hh <;> exact ⟨fun h' => absurd h' (by omega), fun h' => absurd h' (by omega)⟩
  set fA : (Fin a → Bool) → ℝ := fun u => if A (u, fun _ => false) then 1 else 0
  have hAω : ∀ ω : Om a b, A ω ↔ A (ω.1, fun _ => false) :=
    fun ω => det_fst (S := {m | m.val < i}) (fun m hm => by simp at hm; omega) hAdet _ _ rfl
  have hind : ∀ ω : Om a b, ∀ x : ℝ, (if A ω then x else 0) = fA ω.1 * x := by
    intro ω x; simp only [fA]; rw [← hAω ω]; split_ifs <;> simp
  have hPF : ∀ ω, P (F ω) = (1 / 2) ^ a * Q (pp a γ (Ssum (g ω.1))) ω.2 := by
    intro ω; rw [hF]; rfl
  have hPF' : ∀ ω, P (Fl c ω) = (1 / 2) ^ a * Q (pp a γ (Ssum (g ω.1))) ω.2 := hPF
  -- probabilities of the two cylinders
  have hπ : pr P A = (1 / 2) ^ a * ∑ u, fA u := by
    unfold pr; simp_rw [hind]; exact sum_PP_fst γ fA
  have hπ' : pr P A' = (1 / 2) ^ a * ∑ u, fA u := by
    rw [pr_flip (Fl_invol c) hAF]
    simp_rw [hind, hPF']
    rw [sum_fst_gen fA (fun u v => (1 / 2) ^ a * Q (pp a γ (Ssum (g u))) v)]
    simp_rw [← Finset.mul_sum, sum_Q, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _; ring
  have hN' : pr P (fun ω => B ω ∧ A' ω) = ∑ ω, if B ω ∧ A ω then P (F ω) else 0 :=
    by
      convert pr_flip (P := P) (A := fun ω => B ω ∧ A ω) (A' := fun ω => B ω ∧ A' ω)
        (Fl_invol c) (fun ω => and_congr (hBF ω) (hAF ω))
  -- the numerator difference
  have hdiff : |pr P (fun ω => B ω ∧ A' ω) - pr P (fun ω => B ω ∧ A ω)| ≤ D * pr P A := by
    rw [hN']; unfold pr
    rw [← Finset.sum_sub_distrib]
    simp only [ite_cl]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ ω : Om a b, |(if B ω ∧ A ω then P (F ω) else 0) - (if B ω ∧ A ω then P ω else 0)|
        ≤ fA ω.1 * ((1 / 2) ^ a * |Q (pp a γ (Ssum (g ω.1))) ω.2 - Q (pp a γ (Ssum ω.1)) ω.2|) := by
      intro ω
      rw [← hind]
      by_cases hBA : B ω ∧ A ω
      · rw [ite_eq_left hBA, ite_eq_left hBA,
          ite_eq_left hBA.2, hPF']
        simp only [P, PP]
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ a)]
      · rw [ite_eq_right hBA, ite_eq_right hBA, sub_self,
          abs_zero]
        split_ifs <;> positivity
    refine (Finset.sum_le_sum fun ω _ => h1 ω).trans ?_
    rw [sum_fst_gen fA (fun u v => (1 / 2) ^ a * |Q (pp a γ (Ssum (g u))) v - Q (pp a γ (Ssum u)) v|),
      show (∑ ω, if A ω then P ω else 0) = pr P A from rfl, hπ]
    calc _ ≤ ∑ u, D * ((1 / 2) ^ a * fA u) := by
          apply Finset.sum_le_sum; intro u _
          rw [← Finset.mul_sum]
          have hfA : 0 ≤ fA u := by simp only [fA]; split_ifs <;> norm_num
          have := hD (g u) u ⟨c.val, hc⟩ (fun m hm => by simp [g, Function.update_of_ne hm])
          have h2 : (0 : ℝ) ≤ (1 / 2) ^ a := by positivity
          calc fA u * ((1 / 2) ^ a * ∑ v, |Q (pp a γ (Ssum (g u))) v - Q (pp a γ (Ssum u)) v|)
              ≤ fA u * ((1 / 2) ^ a * D) := by gcongr
            _ = D * ((1 / 2) ^ a * fA u) := by ring
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
  unfold cnd
  rw [hπ', ← hπ]
  rcases (pr_nonneg (fun ω => PP_nonneg (b := b) ha hγ0 hγ ω) A).eq_or_lt with h0 | h0
  · rw [← h0]; simp; exact hD0
  · rw [← sub_div, abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_sub_comm]; exact hdiff

lemma Q_update {L : ℕ} (p : ℝ) (v : Fin L → Bool) (c : Fin L) (x : Bool) :
    Q p (Function.update v c x) * bq p (v c) = Q p v * bq p x := by
  unfold Q
  rw [← Finset.mul_prod_erase univ _ (mem_univ c), ← Finset.mul_prod_erase univ _ (mem_univ c)]
  have : ∏ m ∈ univ.erase c, bq p (Function.update v c x m) = ∏ m ∈ univ.erase c, bq p (v m) := by
    apply Finset.prod_congr rfl; intro m hm
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  rw [this]; simp; ring

/-- Rows `i > a`: the coefficients vanish. -/
lemma eta_second {a b : ℕ} (ha : 0 < a) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2)
    (i j : ℕ) (hai : a < i) (hij : i < j) (hjn : j ≤ a + b) :
    eta (PP a b γ) (XX a b) i j ≤ 0 := by
  apply eta_le
  intro y w w' B hB
  by_cases hww : w = w'
  · rw [cnd_eq_of_w hww]
  have hw' : w' = !w := by cases w <;> cases w' <;> simp_all
  subst hw'
  have hi : 1 ≤ i := by omega
  have hin : i ≤ a + b := by omega
  set P := PP a b γ
  set A := cyl (XX a b) i y w
  set A' := cyl (XX a b) i y (!w)
  set c : Fin (a + b) := ⟨i - 1, by omega⟩
  have hc : ¬ c.val < a := by simp [c]; omega
  set c' : Fin b := ⟨c.val - a, by omega⟩
  set F := Fl (a := a) (b := b) c
  have hF : ∀ ω, F ω = (ω.1, Function.update ω.2 c' (!ω.2 c')) := fun ω => by simp [F, Fl, hc, c']
  have hAF : ∀ ω, A' (F ω) ↔ A ω := cyl_Fl i hi hin y w
  have hBF : ∀ ω, B (F ω) ↔ B ω := B_Fl i j hi hin hij hB
  set y1 : Fin a → Bool := fun m => y ⟨m.val, by omega⟩
  set p := pp a γ (Ssum y1)
  obtain ⟨hp0, hp1⟩ := pp_bounds ha hγ0 hγ y1
  set κ := bq p (!w) / bq p w
  have hbw : 0 < bq p w := bq_pos (by linarith) (by linarith) w
  have hκ : 0 < κ := div_pos (bq_pos (by linarith) (by linarith) _) hbw
  have hPF : ∀ ω, A ω → P (F ω) = κ * P ω := by
    intro ω hA
    have h1 : ω.1 = y1 := by
      funext m
      have := (hA ⟨m.val, by omega⟩).1 (by simp; omega)
      rw [XX_lt _ (by simp)] at this; simpa [y1] using this
    have h2 : ω.2 c' = w := by
      have := (hA c).2 rfl
      rw [XX_ge _ hc] at this; simpa [c'] using this
    rw [hF]; simp only [P, PP]; rw [h1, h2]
    have := Q_update p ω.2 c' (!w)
    rw [h2] at this
    simp only [p] at this ⊢
    field_simp
    simp only [κ]; field_simp
    linarith [this]
  have hN' : pr P (fun ω => B ω ∧ A' ω) = κ * pr P (fun ω => B ω ∧ A ω) := by
    rw [pr_flip (Fl_invol c) (fun ω => and_congr (hBF ω) (hAF ω))]
    unfold pr; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ω _
    split_ifs with h
    · exact hPF ω h.2
    · ring
  have hπ' : pr P A' = κ * pr P A := by
    rw [pr_flip (Fl_invol c) hAF]
    unfold pr; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ω _
    split_ifs with h
    · exact hPF ω h
    · ring
  unfold cnd
  rw [hN', hπ', mul_div_mul_left _ _ hκ.ne']
  simp

/-! ## The φ bound -/

def Tset (b k : ℕ) : Finset (Fin b) := univ.filter (fun m : Fin b => k - 1 ≤ m.val)

noncomputable def U {b : ℕ} (k : ℕ) (v : Fin b → Bool) : ℝ := ∑ m ∈ Tset b k, ind (v m)

lemma U_sub {b : ℕ} (k : ℕ) (p : ℝ) (v : Fin b → Bool) :
    ∑ m ∈ Tset b k, (ind (v m) - p) = U k v - (Tset b k).card * p := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; rfl

lemma Q_nonneg {L : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (v : Fin L → Bool) : 0 ≤ Q p v :=
  Finset.prod_nonneg fun m _ => by cases v m <;> simp [bq] <;> linarith

lemma upper_tail {b k : ℕ} {p t : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ht : 0 < t) :
    ∑ v : Fin b → Bool, (if (Tset b k).card * p + t ≤ U k v then Q p v else 0)
      ≤ (Tset b k).card * (p * (1 - p)) / t ^ 2 := by
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) (chebyshev h0 h1 (Tset b k) ht)
  have hQ := Q_nonneg h0 h1 v
  rw [U_sub]
  split_ifs with h h'
  · exact le_rfl
  · exact absurd (le_trans (by linarith) (le_abs_self _)) h'
  · exact hQ
  · exact le_rfl

lemma lower_tail {b k : ℕ} {p t : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ht : 0 < t) :
    ∑ v : Fin b → Bool, (if U k v ≤ (Tset b k).card * p - t then Q p v else 0)
      ≤ (Tset b k).card * (p * (1 - p)) / t ^ 2 := by
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) (chebyshev h0 h1 (Tset b k) ht)
  have hQ := Q_nonneg h0 h1 v
  rw [U_sub]
  split_ifs with h h'
  · exact le_rfl
  · exact absurd (le_trans (by linarith) (neg_le_abs _)) h'
  · exact hQ
  · exact le_rfl

lemma tail_bound {L p t : ℝ} (hL : 0 < L) (ht : t = L * γ' / 4) (hγ' : 0 < γ') :
    L * (p * (1 - p)) / t ^ 2 ≤ 4 / (L * γ' ^ 2) := by
  subst ht
  have : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : 4 * (L * γ' / 4) ^ 2 = L * γ' ^ 2 * (L / 4) := by ring
  rw [e, mul_comm (L * (p * (1 - p)))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith

lemma half_count (a : ℕ) :
    2 * ∑ u : Fin a → Bool, (if Ssum u < a / 2 then (1 : ℝ) else 0) ≤ 2 ^ a := by
  set ng : (Fin a → Bool) → (Fin a → Bool) := fun u m => !u m
  have hng : Function.Involutive ng := fun u => by funext m; simp [ng]
  have hS : ∀ u, Ssum (ng u) = a - Ssum u := by
    intro u; unfold Ssum
    rw [show (a : ℝ) = ∑ _m : Fin a, (1 : ℝ) by simp, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro m _; simp only [ng]; cases u m <;> simp [ind]
  have e : ∑ u : Fin a → Bool, (if Ssum u < a / 2 then (1 : ℝ) else 0)
      = ∑ u : Fin a → Bool, (if a / 2 < Ssum u then (1 : ℝ) else 0) := by
    rw [← Equiv.sum_comp (hng.toPerm ng)]
    apply Finset.sum_congr rfl; intro u _
    simp only [Function.Involutive.coe_toPerm, hS]
    congr 1; apply propext; constructor <;> intro h <;> linarith
  have : ∑ u : Fin a → Bool, ((if Ssum u < a / 2 then (1 : ℝ) else 0) +
      (if a / 2 < Ssum u then (1 : ℝ) else 0)) ≤ ∑ _u : Fin a → Bool, (1 : ℝ) := by
    apply Finset.sum_le_sum; intro u _
    split_ifs with h1 h2 <;> linarith
  rw [Finset.sum_add_distrib, ← e] at this
  have h2 : ∑ _u : Fin a → Bool, (1 : ℝ) = 2 ^ a := by
    simp [Fintype.card_fun, Fintype.card_bool]
  linarith

lemma phi_lower {a b : ℕ} (ha : 0 < a) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 2) (k : ℕ)
    (hk1 : 1 ≤ k) (hkb : k ≤ b) :
    1 / 2 - 8 / ((Tset b k).card * γ ^ 2) ≤ phi (PP a b γ) (XX a b) k := by
  set L : ℝ := ((Tset b k).card : ℝ)
  have hL : 0 < L := by
    have : (⟨k - 1, by omega⟩ : Fin b) ∈ Tset b k := by simp [Tset]; omega
    have := Finset.card_pos.2 ⟨_, this⟩
    simp only [L]; exact_mod_cast this
  set τ : ℝ := L * (1 / 2 - γ / 4)
  set t : ℝ := L * γ / 4
  have ht : 0 < t := by positivity
  set u0 : Fin a → Bool := fun _ => false
  set A : Om a b → Prop := fun ω => ω.1 = u0
  set B : Om a b → Prop := fun ω => U k ω.2 ≤ τ
  set P := PP a b γ
  have hP := fun ω => PP_nonneg (b := b) ha hγ0.le hγ ω
  have hAdet : Det (XX a b) {m | m.val < a} A := by
    intro ω ω' h
    have : ω.1 = ω'.1 := by
      funext m
      have := h ⟨m.val, by omega⟩ (by simp)
      rwa [XX_lt _ (by simp), XX_lt _ (by simp)] at this
    simp only [A, this]
  have hBdet : Det (XX a b) {m | a + k - 1 ≤ m.val} B := by
    intro ω ω' h
    have : U k ω.2 = U k ω'.2 := by
      unfold U; apply Finset.sum_congr rfl; intro m hm
      simp only [Tset, Finset.mem_filter] at hm
      have := h ⟨a + m.val, by omega⟩ (by simp; omega)
      rw [XX_ge _ (by simp), XX_ge _ (by simp)] at this
      simp at this; rw [this]
    simp only [B, this]
  have hfst : ∀ (f : (Fin a → Bool) → ℝ) (h : (Fin a → Bool) → (Fin b → Bool) → ℝ),
      ∑ ω : Om a b, f ω.1 * h ω.1 ω.2 = ∑ u, f u * ∑ v, h u v := sum_fst_gen
  -- P(A)
  have hprA : pr P A = (1 / 2) ^ a := by
    unfold pr
    have := sum_PP_fst (b := b) γ (fun u => if u = u0 then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      mul_one] at this
    rw [← this]
    apply Finset.sum_congr rfl; intro ω _; simp only [A, P]
  set p0 := pp a γ (Ssum u0)
  have hp0 : p0 = 1 / 2 - γ / 2 := by
    have hS0 : Ssum u0 = 0 := by simp [Ssum, u0, ind]
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    have e : γ * (0 - (a : ℝ) / 2) / a = -(γ / 2) := by rw [div_eq_iff ha']; ring
    simp only [p0, pp, hS0, e]; ring
  have hBA : pr P (fun ω => B ω ∧ A ω) =
      (1 / 2) ^ a * ∑ v : Fin b → Bool, (if U k v ≤ τ then Q p0 v else 0) := by
    unfold pr
    have := hfst (fun u => if u = u0 then 1 else 0)
      (fun u v => if U k v ≤ τ then (1 / 2) ^ a * Q (pp a γ (Ssum u)) v else 0)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    rw [Finset.mul_sum]
    convert this using 2 with ω _ v _
    · simp only [A, B, P, PP]; split_ifs <;> simp_all
    · simp only [p0]; split_ifs <;> simp
  have hcnd : 1 - 4 / (L * γ ^ 2) ≤ cnd P B A := by
    unfold cnd; rw [hBA, hprA, mul_div_cancel_left₀ _ (by positivity)]
    have hsplit : ∑ v : Fin b → Bool, (if U k v ≤ τ then Q p0 v else 0) +
        ∑ v : Fin b → Bool, (if L * p0 + t ≤ U k v then Q p0 v else 0) ≥ 1 := by
      rw [← Finset.sum_add_distrib, ← sum_Q (L := b) p0]
      apply Finset.sum_le_sum; intro v _
      have : 0 ≤ Q p0 v := Q_nonneg (by rw [hp0]; linarith) (by rw [hp0]; linarith) v
      have hτ : τ = L * p0 + t := by simp only [τ, t]; rw [hp0]; ring
      split_ifs with h1 h2 <;> linarith
    have h1 := upper_tail (b := b) (k := k) (p := p0) (by rw [hp0]; linarith)
      (by rw [hp0]; linarith) ht
    have h2 := tail_bound (p := p0) hL rfl hγ0
    simp only [L, t] at h1 h2 hsplit ⊢
    linarith
  -- P(B)
  have hprB : pr P B ≤ 1 / 2 + 4 / (L * γ ^ 2) := by
    unfold pr
    have := hfst (fun _ => 1)
      (fun u v => if U k v ≤ τ then (1 / 2) ^ a * Q (pp a γ (Ssum u)) v else 0)
    simp only [one_mul] at this
    rw [show (∑ ω : Om a b, if B ω then P ω else 0) = ∑ ω : Om a b,
        (if U k ω.2 ≤ τ then (1 / 2) ^ a * Q (pp a γ (Ssum ω.1)) ω.2 else 0) from rfl, this]
    have hg : ∀ u : Fin a → Bool, ∑ v : Fin b → Bool,
        (if U k v ≤ τ then (1 / 2) ^ a * Q (pp a γ (Ssum u)) v else 0) ≤
        (1 / 2) ^ a * ((if Ssum u < a / 2 then 1 else 0) + 4 / (L * γ ^ 2)) := by
      intro u
      obtain ⟨hp1, hp2⟩ := pp_bounds ha hγ0.le hγ u
      set pu := pp a γ (Ssum u)
      rw [show (∑ v : Fin b → Bool, if U k v ≤ τ then (1 / 2) ^ a * Q pu v else 0) =
        (1 / 2) ^ a * ∑ v : Fin b → Bool, (if U k v ≤ τ then Q pu v else 0) by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> simp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h4 : 0 ≤ 4 / (L * γ ^ 2) := by positivity
      by_cases hs : Ssum u < a / 2
      · rw [ite_eq_left hs]
        have : ∑ v : Fin b → Bool, (if U k v ≤ τ then Q pu v else 0) ≤ 1 := by
          rw [← sum_Q (L := b) pu]
          apply Finset.sum_le_sum; intro v _
          split_ifs
          · exact le_rfl
          · exact Q_nonneg (by linarith) (by linarith) v
        linarith
      · rw [ite_eq_right hs, zero_add]
        have hpu : 1 / 2 ≤ pu := by
          simp only [pu, pp]
          have : 0 ≤ γ * (Ssum u - a / 2) / a :=
            div_nonneg (mul_nonneg hγ0.le (by linarith)) (Nat.cast_nonneg a)
          linarith
        have hle : ∑ v : Fin b → Bool, (if U k v ≤ τ then Q pu v else 0) ≤
            ∑ v : Fin b → Bool, (if U k v ≤ L * pu - t then Q pu v else 0) := by
          apply Finset.sum_le_sum; intro v _
          have : τ ≤ L * pu - t := by simp only [τ, t]; nlinarith
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (h1.trans this) h2
          · exact Q_nonneg (by linarith) (by linarith) v
          · exact le_rfl
        have h1 := lower_tail (b := b) (k := k) (p := pu) (by linarith) (by linarith) ht
        have h2 := tail_bound (p := pu) hL rfl hγ0
        simp only [L, t] at h1 h2 hle ⊢
        linarith
    refine (Finset.sum_le_sum fun u _ => hg u).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hc := half_count a
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    have e : ((1 : ℝ) / 2) ^ a * 2 ^ a = 1 := by rw [← mul_pow]; norm_num
    push_cast
    rw [mul_add, ← mul_assoc, e, one_mul]
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ a := by positivity
    have := mul_le_mul_of_nonneg_left hc h0
    rw [e] at this
    linarith
  have hApos : 0 < pr P A := by rw [hprA]; positivity
  have := le_phi hP (PP_sum γ) (i := a) (k := k) ha (by omega) hAdet hApos
    (by simpa using hBdet)
  have h8 : 8 / (L * γ ^ 2) = 4 / (L * γ ^ 2) + 4 / (L * γ ^ 2) := by ring
  rw [h8]
  linarith [le_abs_self (cnd P B A - pr P B)]

/-! ## Main theorem -/

lemma phi_nonneg (P : Ω → ℝ) (X : Fin n → Ω → Bool) (k : ℕ) : 0 ≤ phi P X k :=
  Real.sSup_nonneg (by rintro r ⟨i, -, -, A, B, -, -, -, rfl⟩; exact abs_nonneg _)

lemma Tset_card (b k : ℕ) (hk : 1 ≤ k) : (b : ℝ) - k + 1 ≤ (Tset b k).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin b)))
    (p := fun m : Fin b => k - 1 ≤ m.val)
  have e : univ.filter (fun m : Fin b => ¬ (k - 1 ≤ m.val)) =
      univ.filter (fun m : Fin b => (m : ℕ) < k - 1) := by
    ext m; simp; omega
  rw [e, Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at h1
  have : (Tset b k).card + k ≥ b + 1 := by
    simp only [Tset]; omega
  have : ((Tset b k).card : ℝ) + k ≥ b + 1 := by exact_mod_cast this
  linarith

/-- **Theorem.** The η-mixing row sums stay below `132` while `∑ φ_k` is unbounded. -/
theorem main (C : ℝ) : ∃ (n : ℕ) (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ) (X : Fin n → Ω → Bool),
    (∀ ω, 0 < P ω) ∧ ∑ ω, P ω = 1 ∧
    (∀ i ∈ Icc 1 n, ∑ j ∈ Ioc i n, eta P X i j ≤ 132) ∧
    C ≤ ∑ k ∈ Icc 1 (n - 1), phi P X k := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, max 40 (3 * C) ≤ N := exists_nat_ge _
  have hN40 : (40 : ℝ) ≤ N := le_trans (le_max_left _ _) hN
  have hNC : 3 * C ≤ N := le_trans (le_max_right _ _) hN
  have hNpos' : (0 : ℝ) < N := by linarith
  have hNnat : 40 ≤ N := by exact_mod_cast hN40
  set a := N ^ 2 with ha_def
  have ha : 0 < a := by positivity
  have haR : (a : ℝ) = (N : ℝ) ^ 2 := by simp [a]
  set γ : ℝ := 20 / N with hγ_def
  have hγ0 : 0 < γ := by positivity
  have hγ : γ ≤ 1 / 2 := by rw [hγ_def, div_le_iff₀ hNpos']; linarith
  refine ⟨a + a, Om a a, inferInstance, PP a a γ, XX a a, PP_pos ha hγ0.le hγ, PP_sum γ, ?_, ?_⟩
  · -- η̄ row sums
    set D : ℝ := 66 / (N : ℝ) ^ 2
    have hD : ∀ u u' : Fin a → Bool, ∀ c : Fin a, (∀ m, m ≠ c → u m = u' m) →
        ∑ v : Fin a → Bool, |Q (pp a γ (Ssum u)) v - Q (pp a γ (Ssum u')) v| ≤ D := by
      intro u u' c hc
      obtain ⟨h0, h1⟩ := pp_bounds ha hγ0.le hγ u'
      have hy : (a : ℝ) * (16 / 3 * (γ / a) ^ 2) = 6400 / (3 * (N : ℝ) ^ 4) := by
        rw [haR, hγ_def]; field_simp; ring
      have hN4 : (40 : ℝ) ^ 4 ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hN40 4
      have hsmall : (a : ℝ) * (16 / 3 * (γ / a) ^ 2) ≤ 1 := by
        rw [hy, div_le_one (by positivity)]; linarith
      have hb := l1_bound (L := a) h0 h1 (pp_diff hγ0.le u u' c hc) hsmall
      rw [hy] at hb
      have hD2 : 2 * (6400 / (3 * (N : ℝ) ^ 4)) ≤ D ^ 2 := by
        have e : D ^ 2 = 4356 / (N : ℝ) ^ 4 := by simp only [D]; field_simp; norm_num
        rw [e, show 2 * (6400 / (3 * (N : ℝ) ^ 4)) = (12800 / 3) / (N : ℝ) ^ 4 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have hS0 : 0 ≤ ∑ v : Fin a → Bool, |Q (pp a γ (Ssum u)) v - Q (pp a γ (Ssum u')) v| :=
        Finset.sum_nonneg fun v _ => abs_nonneg _
      exact (pow_le_pow_iff_left₀ hS0 (by positivity) (two_ne_zero)).1 (hb.trans hD2)
    intro i hi
    rw [Finset.mem_Icc] at hi
    by_cases hia : i ≤ a
    · have hterm : ∀ j ∈ Ioc i (a + a), eta (PP a a γ) (XX a a) i j ≤ D := by
        intro j hj; rw [Finset.mem_Ioc] at hj
        exact eta_first ha hγ0.le hγ hD i j hi.1 hia hj.1
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul, Nat.card_Ioc]
      have hc : ((a + a - i : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
        have : a + a - i ≤ a + a := Nat.sub_le _ _
        have : ((a + a - i : ℕ) : ℝ) ≤ ((a + a : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      have hD0 : 0 ≤ D := by positivity
      calc ((a + a - i : ℕ) : ℝ) * D ≤ 2 * (N : ℝ) ^ 2 * D := by gcongr
        _ = 132 := by simp only [D]; field_simp; norm_num
    · rw [not_le] at hia
      have hterm : ∀ j ∈ Ioc i (a + a), eta (PP a a γ) (XX a a) i j ≤ 0 := by
        intro j hj; rw [Finset.mem_Ioc] at hj
        exact eta_second ha hγ0.le hγ i j hia hj.1 hj.2
      have := Finset.sum_le_sum hterm
      simp at this; linarith
  · -- ∑ φ_k
    have hsub : Icc 1 N ⊆ Icc 1 (a + a - 1) := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢
      have : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
      omega
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => phi_nonneg _ _ k))
    have hk : ∀ k ∈ Icc 1 N, (2 / 5 : ℝ) ≤ phi (PP a a γ) (XX a a) k := by
      intro k hk; rw [Finset.mem_Icc] at hk
      have hkb : k ≤ a := le_trans hk.2 (Nat.le_self_pow two_ne_zero N)
      have hl := phi_lower ha hγ0 hγ k hk.1 hkb
      have hT := Tset_card a k hk.1
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk.2
      have hL : (N : ℝ) ^ 2 / 2 ≤ (Tset a k).card := by
        rw [haR] at hT; nlinarith
      have hLγ : 200 ≤ ((Tset a k).card : ℝ) * γ ^ 2 := by
        have e : (N : ℝ) ^ 2 / 2 * γ ^ 2 = 200 := by rw [hγ_def]; field_simp; norm_num
        rw [← e]; gcongr
      have : 8 / (((Tset a k).card : ℝ) * γ ^ 2) ≤ 8 / 200 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLγ
      linarith
    refine le_trans ?_ (Finset.sum_le_sum hk)
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
    linarith

/-- **Corollary.** The conjectured inequality `½ ∑_k φ_k ≤ 1 + max_i ∑_{j>i} η̄_ij` fails. -/
theorem conjecture_false : ∃ (n : ℕ) (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ)
    (X : Fin n → Ω → Bool), (∀ ω, 0 < P ω) ∧ ∑ ω, P ω = 1 ∧
    ∀ i ∈ Icc 1 n, 1 + ∑ j ∈ Ioc i n, eta P X i j < (1 / 2) * ∑ k ∈ Icc 1 (n - 1), phi P X k := by
  obtain ⟨n, Ω, _, P, X, h0, h1, h2, h3⟩ := main 300
  exact ⟨n, Ω, inferInstance, P, X, h0, h1, fun i hi => by linarith [h2 i hi]⟩

end KM

#print axioms KM.main
#print axioms KM.conjecture_false
