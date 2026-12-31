import Mathlib

/-! Burgarth, "Identifying combinatorially symmetric Hidden Markov Models" (ELA 34, 2018; arXiv:1709.02932), Section 4: the two conjectures settled. -/

open Matrix Finset Fin.CommRing

namespace HMMCycle
variable {S : ℕ} [NeZero S]

theorem natCast_ne_zero' {k : ℕ} (h0 : 0 < k) (hk : k < S) : ((k : ℕ) : Fin S) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hk] at this
  simp at this; omega

theorem add_one_ne_sub_one (hS : 3 ≤ S) (i : Fin S) : i + 1 ≠ i - 1 := by
  intro h
  have e : (i - 1) + ((2:ℕ) : Fin S) = (i - 1) + 0 := by
    push_cast
    calc (i - 1) + 2 = i + 1 := by ring
      _ = i - 1 := h
      _ = (i - 1) + 0 := (add_zero _).symm
  exact natCast_ne_zero' (by norm_num) (by omega) (add_left_cancel e)

theorem add_one_ne (hS : 2 ≤ S) (i : Fin S) : i + 1 ≠ i := by
  intro h
  have e : i + ((1:ℕ) : Fin S) = i + 0 := by rw [add_zero]; push_cast; exact h
  exact natCast_ne_zero' (by norm_num) (by omega) (add_left_cancel e)

theorem add_two_ne (hS : 3 ≤ S) (i : Fin S) : i + 1 + 1 ≠ i := by
  intro h
  have e : i + ((2:ℕ) : Fin S) = i + 0 := by
    rw [add_zero]; push_cast
    calc i + 2 = i + 1 + 1 := by ring
      _ = i := h
  exact natCast_ne_zero' (by norm_num) (by omega) (add_left_cancel e)

/-- Transition matrices of a discrete-time Markov chain whose graph is the directed
cycle `i → i+1` (with possible self-loops): row stochastic, positive on every arc
`i → i+1`, zero off the arcs and the diagonal. -/
def IsCyc (P : Matrix (Fin S) (Fin S) ℝ) : Prop :=
  (∀ i j, j ≠ i → j ≠ i + 1 → P i j = 0) ∧ (∀ i, 0 < P i (i + 1)) ∧
    (∀ i, ∀ j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1)

/-- The observations on the set `A` of states: all `(P^n)_{ij}`, `i j ∈ A`, `n ∈ ℕ`
(Burgarth, Lemma 1). -/
def SameData (A : Finset (Fin S)) (P Q : Matrix (Fin S) (Fin S) ℝ) : Prop :=
  ∀ n : ℕ, ∀ i ∈ A, ∀ j ∈ A, (P ^ n) i j = (Q ^ n) i j

/-- Observing `A` identifies every chain on the directed cycle. -/
def Identifies (A : Finset (Fin S)) : Prop :=
  ∀ P Q : Matrix (Fin S) (Fin S) ℝ, IsCyc P → IsCyc Q → SameData A P Q → P = Q

theorem row_sum (hS : 2 ≤ S) {P : Matrix (Fin S) (Fin S) ℝ} (hP : IsCyc P) (i : Fin S) :
    P i i + P i (i + 1) = 1 := by
  rw [← hP.2.2.2 i]
  exact (Fintype.sum_eq_add i (i + 1) (add_one_ne hS i).symm
    (fun x hx => hP.1 i x hx.1 hx.2)).symm

theorem mul_entry (hS : 2 ≤ S) {P : Matrix (Fin S) (Fin S) ℝ} (hP : IsCyc P)
    (M : Matrix (Fin S) (Fin S) ℝ) (a b : Fin S) :
    (P * M) a b = P a a * M a b + P a (a + 1) * M (a + 1) b := by
  rw [Matrix.mul_apply]
  exact Fintype.sum_eq_add a (a + 1) (add_one_ne hS a).symm
    (fun x hx => by rw [hP.1 a x hx.1 hx.2, zero_mul])

theorem eq_of_diag (hS : 2 ≤ S) {P Q : Matrix (Fin S) (Fin S) ℝ} (hP : IsCyc P) (hQ : IsCyc Q)
    (h : ∀ i, P i i = Q i i) : P = Q := by
  ext i j
  by_cases h1 : j = i
  · subst h1; exact h j
  by_cases h2 : j = i + 1
  · subst h2; have := row_sum hS hP i; have := row_sum hS hQ i; have := h i; linarith
  rw [hP.1 i j h1 h2, hQ.1 i j h1 h2]

/-- **Positive part.** If no two cyclically consecutive states are hidden, the
observations on `A` determine the chain. -/
theorem identifies_of (hS : 3 ≤ S) {A : Finset (Fin S)}
    (hA : ∀ h, h ∉ A → h - 1 ∈ A ∧ h + 1 ∈ A) : Identifies A := by
  intro P Q hP hQ hD
  have hS2 : 2 ≤ S := by omega
  have diagA : ∀ a ∈ A, P a a = Q a a := fun a ha => by
    simpa using hD 1 a ha a ha
  apply eq_of_diag hS2 hP hQ
  intro i
  by_cases hi : i ∈ A
  · exact diagA i hi
  obtain ⟨h1, h2⟩ := hA i hi
  set a := i - 1 with ha
  have hai : a + 1 = i := by rw [ha]; ring
  have d2 := hD 2 a h1 (i + 1) h2
  rw [pow_two, pow_two, mul_entry hS2 hP, mul_entry hS2 hQ, hai] at d2
  have hne1 : i + 1 ≠ a := add_one_ne_sub_one hS i
  have hne2 : i + 1 ≠ a + 1 := by rw [hai]; exact add_one_ne hS2 i
  rw [hP.1 a (i + 1) hne1 hne2, hQ.1 a (i + 1) hne1 hne2] at d2
  have e1 := diagA a h1
  have rP := row_sum hS2 hP a; have rQ := row_sum hS2 hQ a
  rw [hai] at rP rQ
  have eai : P a i = Q a i := by linarith
  have pos := hP.2.1 a; rw [hai] at pos
  rw [eai] at d2
  have : P i (i + 1) = Q i (i + 1) := by
    have hq : Q a i ≠ 0 := by rw [← eai]; exact pos.ne'
    have := d2; simp at this
    rcases this with h | h
    · exact h
    · exact absurd h hq
  have := row_sum hS2 hP i; have := row_sum hS2 hQ i; linarith

/-- The cycle chain with diagonal `d`. -/
def cyc (d : Fin S → ℝ) : Matrix (Fin S) (Fin S) ℝ :=
  fun i j => if j = i then d i else if j = i + 1 then 1 - d i else 0

theorem isCyc_cyc (hS : 2 ≤ S) (d : Fin S → ℝ) (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i < 1) :
    IsCyc (cyc d) := by
  refine ⟨fun i j h1 h2 => by simp [cyc, h1, h2], fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · simp [cyc, (add_one_ne hS i)]; linarith [h1 i]
  · unfold cyc; split_ifs
    · exact h0 i
    · linarith [h1 i]
    · exact le_refl _
  · rw [Fintype.sum_eq_add i (i + 1) (add_one_ne hS i).symm
      (fun x hx => by simp [cyc, hx.1, hx.2])]
    simp [cyc, (add_one_ne hS i)]

/-- **Negative part.** If two consecutive states `h, h+1` are hidden, two different
chains give the same observations. -/
theorem not_identifies (hS : 3 ≤ S) {A : Finset (Fin S)} (h : Fin S) (hh : h ∉ A)
    (hh1 : h + 1 ∉ A) : ¬ Identifies A := by
  intro hId
  have hS2 : 2 ≤ S := by omega
  let dP : Fin S → ℝ := fun i => if i = h then 1/3 else if i = h + 1 then 2/3 else 1/2
  let dQ : Fin S → ℝ := fun i => if i = h then 2/3 else if i = h + 1 then 1/3 else 1/2
  let T : Matrix (Fin S) (Fin S) ℝ := fun i j =>
    if i = h + 1 then (if j = h then -1 else if j = h + 1 then 2 else 0)
    else (if j = i then 1 else 0)
  have n1 := add_one_ne hS2 h
  have n2 := add_two_ne hS h
  have n3 := add_one_ne hS2 (h + 1)
  have hdP0 : ∀ i, 0 ≤ dP i := fun i => by simp only [dP]; split_ifs <;> norm_num
  have hdP1 : ∀ i, dP i < 1 := fun i => by simp only [dP]; split_ifs <;> norm_num
  have hdQ0 : ∀ i, 0 ≤ dQ i := fun i => by simp only [dQ]; split_ifs <;> norm_num
  have hdQ1 : ∀ i, dQ i < 1 := fun i => by simp only [dQ]; split_ifs <;> norm_num
  have cP := isCyc_cyc hS2 dP hdP0 hdP1
  have cQ := isCyc_cyc hS2 dQ hdQ0 hdQ1
  -- the intertwining relation `Q T = T P`
  have key : cyc dQ * T = T * cyc dP := by
    ext i j
    rw [mul_entry hS2 cQ]
    rw [Matrix.mul_apply]
    by_cases hi1 : i = h + 1
    · subst hi1
      rw [Fintype.sum_eq_add h (h + 1) n1.symm (fun x hx => by simp [T, hx.1, hx.2])]
      simp only [cyc, dP, dQ, T]
      simp only [ite_true, n1, n2, n3, ite_false]
      by_cases j1 : j = h <;> by_cases j2 : j = h + 1 <;> by_cases j3 : j = h + 1 + 1 <;>
        simp_all <;> norm_num
    · rw [Fintype.sum_eq_single i (fun x hx => by simp [T, hi1, hx])]
      by_cases hi0 : i = h
      · subst hi0
        simp only [cyc, dP, dQ, T]
        simp only [ite_true, n1, ite_false, hi1]
        by_cases j1 : j = i <;> by_cases j2 : j = i + 1 <;> simp_all <;> norm_num
      · have hi2 : i + 1 ≠ h + 1 := fun e => hi0 (add_right_cancel e)
        simp only [cyc, dP, dQ, T]
        simp only [ite_true, hi0, hi1, hi2, ite_false]
        by_cases j1 : j = i <;> by_cases j2 : j = i + 1 <;> simp_all
  have powk : ∀ n : ℕ, cyc dQ ^ n * T = T * cyc dP ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, key, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc]
  have hD : SameData A (cyc dP) (cyc dQ) := by
    intro n a ha b hb
    have hah : a ≠ h + 1 := fun e => hh1 (e ▸ ha)
    have hbh : b ≠ h := fun e => hh (e ▸ hb)
    have hbh1 : b ≠ h + 1 := fun e => hh1 (e ▸ hb)
    have e := congrFun (congrFun (powk n) a) b
    rw [Matrix.mul_apply, Matrix.mul_apply] at e
    rw [Fintype.sum_eq_single b (fun x hx => by
      simp only [T]; split_ifs <;> simp_all)] at e
    rw [Fintype.sum_eq_single a (fun x hx => by simp only [T, if_neg hah, if_neg hx, zero_mul])] at e
    simp [T, hah, hbh, hbh1] at e
    exact e.symm
  have := congrFun (congrFun (hId _ _ cP cQ hD) h) h
  simp [cyc, dP, dQ] at this
  norm_num at this

/-- **Exact criterion.** Observing `A` identifies every chain on the directed cycle
iff no two consecutive states are hidden. -/
theorem identifies_iff (hS : 3 ≤ S) (A : Finset (Fin S)) :
    Identifies A ↔ ∀ h, h ∉ A → h - 1 ∈ A ∧ h + 1 ∈ A := by
  refine ⟨fun hI h hh => ⟨?_, ?_⟩, identifies_of hS⟩
  · by_contra h1
    exact not_identifies hS (h - 1) h1 (by rw [sub_add_cancel]; exact hh) hI
  · by_contra h1
    exact not_identifies hS h hh h1 hI

/-- Any identifying set has at least half of the states. -/
theorem card_bound (hS : 3 ≤ S) {A : Finset (Fin S)} (hI : Identifies A) : S ≤ 2 * A.card := by
  have hA := (identifies_iff hS A).1 hI
  have : (univ \ A).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun h => h + 1)
    · intro h hh; simp at hh; exact (hA h (by simpa using hh)).2
    · intro x _ y _ e; exact add_right_cancel e
  have h2 := Finset.card_sdiff_add_card_inter univ A
  simp at h2
  omega

theorem natCast_ne {a b : ℕ} (ha : a < S) (hb : b < S) (h : a ≠ b) :
    ((a : ℕ) : Fin S) ≠ ((b : ℕ) : Fin S) := by
  intro e
  have := congrArg Fin.val e
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

/-- **Burgarth's directed-cycle conjecture is false for every `S ≥ 4`**: hiding the two
non-adjacent states `1` and `3` leaves `S - 2` observed states that identify every chain,
so the minimum number of observed states is not `S - 1`. -/
theorem conjecture_false (hS : 4 ≤ S) :
    ∃ A : Finset (Fin S), A.card = S - 2 ∧ Identifies A := by
  let c : ℕ → Fin S := fun k => ((k : ℕ) : Fin S)
  have c13 : c 1 ≠ c 3 := natCast_ne (by omega) (by omega) (by norm_num)
  refine ⟨univ \ {c 1, c 3}, ?_, identifies_of (by omega) ?_⟩
  · rw [Finset.card_sdiff]
    simp [Finset.card_pair c13]
  · intro h hh
    simp only [mem_sdiff, mem_univ, true_and, not_not, mem_insert, mem_singleton] at hh ⊢
    have e01 : c 0 ≠ c 1 := natCast_ne (by omega) (by omega) (by norm_num)
    have e03 : c 0 ≠ c 3 := natCast_ne (by omega) (by omega) (by norm_num)
    have e21 : c 2 ≠ c 1 := natCast_ne (by omega) (by omega) (by norm_num)
    have e23 : c 2 ≠ c 3 := natCast_ne (by omega) (by omega) (by norm_num)
    have s1 : c 1 - 1 = c 0 := by simp [c]
    have a1 : c 1 + 1 = c 2 := by simp [c]; ring
    have s3 : c 3 - 1 = c 2 := by simp [c]; ring
    have a3 : c 3 + 1 = c 4 := by simp [c]; ring
    rcases hh with rfl | rfl
    · rw [s1, a1]; exact ⟨fun h => h.elim e01 e03, fun h => h.elim e21 e23⟩
    · rw [s3, a3]
      refine ⟨fun h => h.elim e21 e23, fun h => h.elim ?_ ?_⟩
      · intro e
        have : c 4 - c 1 = c 3 := by simp [c]; ring
        rw [e, sub_self] at this
        exact natCast_ne_zero' (by norm_num) (by omega) this.symm
      · intro e
        have : c 4 - c 3 = c 1 := by simp [c]; ring
        rw [e, sub_self] at this
        exact natCast_ne_zero' (by norm_num) (by omega) this.symm

end HMMCycle

open Matrix Finset

namespace HMMGen
variable {n : Type*} [Fintype n] [DecidableEq n]

def SameData (A : Finset n) (P Q : Matrix n n ℝ) : Prop :=
  ∀ m : ℕ, ∀ i ∈ A, ∀ j ∈ A, (P ^ m) i j = (Q ^ m) i j

theorem sum_split {A : Finset n} {ℓ : n} (hℓ : ℓ ∉ A) (f : n → ℝ)
    (hf : ∀ j, j ∉ A → j ≠ ℓ → f j = 0) : ∑ j, f j = ∑ j ∈ A, f j + f ℓ := by
  rw [← Finset.sum_subset (subset_univ (insert ℓ A)) (fun j _ hj => by
    simp at hj; exact hf j hj.2 hj.1), sum_insert hℓ, add_comm]

/-- Burgarth's Lemma 2, both directions: if `k ∈ A` has `ℓ ∉ A` as its only neighbour
outside `A`, observations on `A` determine those on `A ∪ {ℓ}`. -/
theorem lemma2 {A : Finset n} {k ℓ : n} (hk : k ∈ A) (hℓ : ℓ ∉ A) {P Q : Matrix n n ℝ}
    (rP : ∀ i, ∑ j, P i j = 1) (rQ : ∀ i, ∑ j, Q i j = 1)
    (sP : ∀ j, j ∉ A → j ≠ ℓ → P k j = 0 ∧ P j k = 0)
    (sQ : ∀ j, j ∉ A → j ≠ ℓ → Q k j = 0 ∧ Q j k = 0)
    (pP : P k ℓ ≠ 0) (pP' : P ℓ k ≠ 0) (hD : SameData A P Q) :
    SameData (insert ℓ A) P Q := by
  have d1 : ∀ i ∈ A, ∀ j ∈ A, P i j = Q i j := fun i hi j hj => by
    simpa using hD 1 i hi j hj
  have ekl : P k ℓ = Q k ℓ := by
    have h1 := rP k; have h2 := rQ k
    rw [sum_split hℓ _ (fun j h1 h2 => (sP j h1 h2).1)] at h1
    rw [sum_split hℓ _ (fun j h1 h2 => (sQ j h1 h2).1)] at h2
    rw [sum_congr rfl (fun j hj => d1 k hk j hj)] at h1
    linarith
  -- rows: (P^m) ℓ i for i ∈ A
  have row : ∀ m, ∀ i ∈ A, (P ^ m) ℓ i = (Q ^ m) ℓ i := by
    intro m i hi
    have e := hD (m + 1) k hk i hi
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply,
      sum_split hℓ _ (fun j h1 h2 => by rw [(sP j h1 h2).1, zero_mul]),
      sum_split hℓ _ (fun j h1 h2 => by rw [(sQ j h1 h2).1, zero_mul]),
      sum_congr rfl (fun j hj => by rw [d1 k hk j hj, hD m j hj i hi]), ekl] at e
    have : Q k ℓ * (P ^ m) ℓ i = Q k ℓ * (Q ^ m) ℓ i := by linarith
    exact mul_left_cancel₀ (ekl ▸ pP) this
  have elk : P ℓ k = Q ℓ k := by simpa using row 1 k hk
  have col : ∀ m, ∀ i ∈ A, (P ^ m) i ℓ = (Q ^ m) i ℓ := by
    intro m i hi
    have e := hD (m + 1) i hi k hk
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply,
      sum_split hℓ _ (fun j h1 h2 => by rw [(sP j h1 h2).2, mul_zero]),
      sum_split hℓ _ (fun j h1 h2 => by rw [(sQ j h1 h2).2, mul_zero]),
      sum_congr rfl (fun j hj => by rw [d1 j hj k hk, hD m i hi j hj]), elk] at e
    have : (P ^ m) i ℓ * Q ℓ k = (Q ^ m) i ℓ * Q ℓ k := by linarith
    exact mul_right_cancel₀ (elk ▸ pP') this
  have dia : ∀ m, (P ^ m) ℓ ℓ = (Q ^ m) ℓ ℓ := by
    intro m
    have e := col (m + 1) k hk
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply,
      sum_split hℓ _ (fun j h1 h2 => by rw [(sP j h1 h2).1, zero_mul]),
      sum_split hℓ _ (fun j h1 h2 => by rw [(sQ j h1 h2).1, zero_mul]),
      sum_congr rfl (fun j hj => by rw [d1 k hk j hj, col m j hj]), ekl] at e
    have : Q k ℓ * (P ^ m) ℓ ℓ = Q k ℓ * (Q ^ m) ℓ ℓ := by linarith
    exact mul_left_cancel₀ (ekl ▸ pP) this
  intro m i hi j hj
  rw [mem_insert] at hi hj
  rcases hi with rfl | hi <;> rcases hj with rfl | hj
  · exact dia m
  · exact row m j hj
  · exact col m i hi
  · exact hD m i hi j hj

/-! First-return decomposition. -/

def Emat (A : Finset n) : Matrix n n ℝ := diagonal (fun i => if i ∈ A then 1 else 0)
def Fmat (A : Finset n) : Matrix n n ℝ := diagonal (fun i => if i ∈ A then 0 else 1)

theorem EF_add (A : Finset n) : Emat A + Fmat A = 1 := by
  rw [Emat, Fmat, diagonal_add, ← diagonal_one]; congr 1; ext i; split_ifs <;> simp
theorem EE (A : Finset n) : Emat A * Emat A = Emat A := by
  rw [Emat, diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
theorem FF (A : Finset n) : Fmat A * Fmat A = Fmat A := by
  rw [Fmat, diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
theorem FE (A : Finset n) : Fmat A * Emat A = 0 := by
  rw [Emat, Fmat, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext i; split_ifs <;> simp

/-- The first-return kernels `K_m = E P F (F P F)^m F P E`. -/
def K (A : Finset n) (P : Matrix n n ℝ) (m : ℕ) : Matrix n n ℝ :=
  Emat A * P * Fmat A * (Fmat A * P * Fmat A) ^ m * Fmat A * P * Emat A

theorem F_pow (E F P : Matrix n n ℝ) (hEF : E + F = 1) (hFF : F * F = F) (j : ℕ) :
    F * P ^ j = ∑ m ∈ range j, (F * P * F) ^ m * (F * P * E) *
      P ^ (j - 1 - m) + (F * P * F) ^ j * F := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : F * P ^ (j + 1) = F * P * E * P ^ j + (F * P * F) * (F * P ^ j) := by
      have : F * P ^ (j + 1) = F * P * (E + F) * P ^ j := by
        rw [hEF, Matrix.mul_one, pow_succ', Matrix.mul_assoc]
      rw [this, Matrix.mul_add, Matrix.add_mul]
      congr 1
      rw [← Matrix.mul_assoc (F * P * F), Matrix.mul_assoc (F * P) F F, hFF]
    rw [h1, ih, Matrix.mul_add, Matrix.mul_sum, sum_range_succ', pow_succ' _ (j)]
    simp only [pow_zero, Matrix.one_mul, Nat.sub_zero, Nat.add_sub_cancel]
    have : ∀ m ∈ range j, F * P * F * ((F * P * F) ^ m * (F * P * E) * P ^ (j - 1 - m)) =
        (F * P * F) ^ (m + 1) * (F * P * E) * P ^ (j - (m + 1)) := by
      intro m hm
      rw [show j - (m + 1) = j - 1 - m by omega, pow_succ']
      simp only [Matrix.mul_assoc]
    rw [sum_congr rfl this, ← Matrix.mul_assoc (F * P * F) ((F * P * F) ^ j) F]
    abel

theorem first_return_gen (E F P : Matrix n n ℝ) (hEF : E + F = 1) (hEE : E * E = E)
    (hFF : F * F = F) (hFE : F * E = 0) (k : ℕ) :
    E * P ^ (k + 2) * E = (E * P * E) * (E * P ^ (k + 1) * E) +
      ∑ m ∈ range (k + 1), (E * P * F * (F * P * F) ^ m * F * P * E) *
        (E * P ^ (k - m) * E) := by
  have step : E * P ^ (k + 2) * E = E * P * E * (E * P ^ (k + 1) * E) +
      E * P * F * (F * P ^ (k + 1)) * E := by
    have : E * P ^ (k + 2) * E = E * P * (E + F) * P ^ (k + 1) * E := by
      rw [hEF, Matrix.mul_one, pow_succ' P (k + 1), ← Matrix.mul_assoc]
    rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    congr 1
    · simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc E E (P ^ (k + 1) * E), hEE]
    · simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc F F (P ^ (k + 1) * E), hFF]
  rw [step, F_pow E F P hEF hFF, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
  have z : E * P * F * ((F * P * F) ^ (k + 1) * F) * E = 0 := by
    simp only [Matrix.mul_assoc, hFE, Matrix.mul_zero]
  rw [z, add_zero]
  refine congrArg (fun X : Matrix n n ℝ => E * P * E * (E * P ^ (k + 1) * E) + X) ?_
  apply sum_congr rfl
  intro m hm
  rw [show k + 1 - 1 - m = k - m by omega]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc E E (P ^ (k - m) * E), hEE]

theorem first_return (A : Finset n) (P : Matrix n n ℝ) (k : ℕ) :
    Emat A * P ^ (k + 2) * Emat A = (Emat A * P * Emat A) * (Emat A * P ^ (k + 1) * Emat A) +
      ∑ m ∈ range (k + 1), K A P m * (Emat A * P ^ (k - m) * Emat A) := by
  unfold K; exact first_return_gen _ _ P (EF_add A) (EE A) (FF A) (FE A) k

theorem K_apply (A : Finset n) (P : Matrix n n ℝ) (m : ℕ) {i j : n} (hi : i ∈ A) (hj : j ∈ A) :
    K A P m i j = ∑ x ∈ univ.filter (· ∉ A), ∑ y ∈ univ.filter (· ∉ A),
      P i x * ((Fmat A * P * Fmat A) ^ m) x y * P y j := by
  set M := (Fmat A * P * Fmat A) ^ m
  have : K A P m = Emat A * (P * Fmat A * M * Fmat A * P) * Emat A := by
    simp only [K, M, Matrix.mul_assoc]
  rw [this, Emat, mul_diagonal, diagonal_mul, if_pos hi, if_pos hj, one_mul, mul_one]
  rw [Matrix.mul_apply]
  have hy : ∀ y, (P * Fmat A * M * Fmat A) i y * P y j =
      (∑ x, P i x * (if x ∈ A then 0 else 1) * M x y) * (if y ∈ A then 0 else 1) * P y j := by
    intro y
    rw [Fmat, mul_diagonal, Matrix.mul_apply]
    congr 2
    refine sum_congr rfl (fun x _ => ?_)
    rw [mul_diagonal]
  simp only [hy, sum_filter, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro x _
  by_cases hx : x ∈ A
  · simp [hx]
  · simp only [hx, if_false, not_false_eq_true, if_true, mul_one]
    apply sum_congr rfl; intro y _
    by_cases hy' : y ∈ A <;> simp [hy']

theorem sameData_iff (A : Finset n) (P Q : Matrix n n ℝ) :
    SameData A P Q ↔ ∀ m, Emat A * P ^ m * Emat A = Emat A * Q ^ m * Emat A := by
  constructor
  · intro h m; ext i j
    simp only [Emat, mul_diagonal, diagonal_mul]
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp [hi, hj, h m i hi j hj]
    all_goals simp [hi, hj]
  · intro h m i hi j hj
    have := congrFun (congrFun (h m) i) j
    simpa [Emat, mul_diagonal, diagonal_mul, hi, hj] using this

/-- The observations on `A` determine every first-return kernel. -/
theorem K_eq {A : Finset n} {P Q : Matrix n n ℝ} (hD : SameData A P Q) (m : ℕ) :
    K A P m = K A Q m := by
  rw [sameData_iff] at hD
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have eP := first_return A P m
    have eQ := first_return A Q m
    rw [sum_range_succ, Nat.sub_self, pow_zero, Matrix.mul_one] at eP eQ
    have hKE : ∀ (R : Matrix n n ℝ) m, K A R m * Emat A = K A R m := fun R m => by
      simp only [K, Matrix.mul_assoc, EE A]
    rw [EE A, hKE] at eP eQ
    have hs : ∑ x ∈ range m, K A P x * (Emat A * P ^ (m - x) * Emat A) =
        ∑ x ∈ range m, K A Q x * (Emat A * Q ^ (m - x) * Emat A) :=
      sum_congr rfl (fun x hx => by rw [ih x (mem_range.1 hx), hD])
    have h1 := hD (m + 2); have h2 := hD (m + 1); have h3 := hD 1
    rw [pow_one] at h3
    rw [h1, h2, h3, hs] at eP
    rw [eP] at eQ
    simp only [pow_one] at eQ
    exact add_left_cancel (add_left_cancel eQ)

end HMMGen

namespace PentaSun
open HMMGen

/-- The penta-sun `H₅` of Burgarth's Figure 1, with states renumbered `0,…,9`
(paper's state `s` is our `s - 1`): pentagon `1-2-3-7-6`, leaves `0-1`, `5-2`, `4-3`,
`9-7`, `8-6`. Observed states in the conjecture: paper's `{9, 10}` = our `{8, 9}`. -/
def L : List (ℕ × ℕ) := [(0,1),(1,2),(2,5),(2,3),(3,4),(3,7),(1,6),(6,7),(6,8),(7,9)]
def adj (i j : Fin 10) : Bool := decide ((i.val, j.val) ∈ L ∨ (j.val, i.val) ∈ L)

/-- Row-stochastic transition matrices with graph `H₅`: zero off the edges and the
diagonal, positive on every edge (both directions); the diagonal is arbitrary. -/
def IsPenta (P : Matrix (Fin 10) (Fin 10) ℝ) : Prop :=
  (∀ i j, i ≠ j → adj i j = false → P i j = 0) ∧ (∀ i j, adj i j = true → 0 < P i j) ∧
    (∀ i, ∑ j, P i j = 1)

theorem step {P Q : Matrix (Fin 10) (Fin 10) ℝ} (hP : IsPenta P) (hQ : IsPenta Q)
    (A : Finset (Fin 10)) (k ℓ : Fin 10) (hk : k ∈ A) (hℓ : ℓ ∉ A)
    (hs : ∀ j : Fin 10, j ∉ A → j ≠ ℓ → k ≠ j ∧ adj k j = false ∧ adj j k = false)
    (h1 : adj k ℓ = true) (h2 : adj ℓ k = true) (hD : SameData A P Q) :
    SameData (insert ℓ A) P Q :=
  lemma2 hk hℓ hP.2.2 hQ.2.2
    (fun j hj hl => ⟨hP.1 k j (hs j hj hl).1 (hs j hj hl).2.1,
      hP.1 j k (Ne.symm (hs j hj hl).1) (hs j hj hl).2.2⟩)
    (fun j hj hl => ⟨hQ.1 k j (hs j hj hl).1 (hs j hj hl).2.1,
      hQ.1 j k (Ne.symm (hs j hj hl).1) (hs j hj hl).2.2⟩)
    (hP.2.1 k ℓ h1).ne' (hP.2.1 ℓ k h2).ne' hD

def A4 : Finset (Fin 10) := {3, 1, 7, 6, 8, 9}

theorem reduce {P Q : Matrix (Fin 10) (Fin 10) ℝ} (hP : IsPenta P) (hQ : IsPenta Q)
    (hD : SameData {8, 9} P Q) : SameData A4 P Q := by
  have h1 := step hP hQ {8, 9} 8 6 (by decide) (by decide) (by decide) (by decide) (by decide) hD
  have h2 := step hP hQ _ 9 7 (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 := step hP hQ _ 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) h2
  exact step hP hQ _ 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) h3

def blk : Fin 10 → Fin 10 := ![0, 1, 2, 3, 4, 2, 6, 7, 8, 9]
def Blk (M : Matrix (Fin 10) (Fin 10) ℝ) : Prop := ∀ x y, blk x ≠ blk y → M x y = 0

theorem Blk_mul {M N : Matrix (Fin 10) (Fin 10) ℝ} (hM : Blk M) (hN : Blk N) : Blk (M * N) := by
  intro x y h
  rw [Matrix.mul_apply]
  apply sum_eq_zero; intro z _
  by_cases hz : blk x = blk z
  · rw [hN z y (hz ▸ h), mul_zero]
  · rw [hM x z hz, zero_mul]

theorem Blk_one : Blk (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
  intro x y h
  have : x ≠ y := fun e => h (e ▸ rfl)
  simp [Matrix.one_apply, this]

theorem R_apply (P : Matrix (Fin 10) (Fin 10) ℝ) (x y : Fin 10) :
    (Fmat A4 * P * Fmat A4) x y =
      (if x ∈ A4 then 0 else 1) * P x y * (if y ∈ A4 then 0 else 1) := by
  simp [Fmat, mul_diagonal, diagonal_mul]

theorem Blk_R {P : Matrix (Fin 10) (Fin 10) ℝ} (hP : IsPenta P) : Blk (Fmat A4 * P * Fmat A4) := by
  intro x y h
  rw [R_apply]
  have : x ∈ A4 ∨ y ∈ A4 ∨ (x ≠ y ∧ adj x y = false) := by revert x y; decide
  rcases this with hx | hy | ⟨hne, ha⟩
  · simp [hx]
  · simp [hy]
  · rw [hP.1 x y hne ha]; simp

theorem Blk_pow {P : Matrix (Fin 10) (Fin 10) ℝ} (hP : IsPenta P) (m : ℕ) :
    Blk ((Fmat A4 * P * Fmat A4) ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact Blk_one
  | succ m ih => rw [pow_succ]; exact Blk_mul ih (Blk_R hP)

theorem hf : univ.filter (· ∉ A4) = ({0, 2, 4, 5} : Finset (Fin 10)) := by decide

section entries
variable {P : Matrix (Fin 10) (Fin 10) ℝ} (hP : IsPenta P)
include hP

theorem r00 (m : ℕ) : ((Fmat A4 * P * Fmat A4) ^ m) 0 0 = P 0 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_eq_single 0 (fun z hz => by
      rw [Blk_pow hP m 0 z (by revert z; decide), zero_mul]), ih, R_apply]
    simp [A4, pow_succ]

theorem r44 (m : ℕ) : ((Fmat A4 * P * Fmat A4) ^ m) 4 4 = P 4 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_eq_single 4 (fun z hz => by
      rw [Blk_pow hP m 4 z (by revert z; decide), zero_mul]), ih, R_apply]
    simp [A4, pow_succ]

theorem r22 (m : ℕ) : ((Fmat A4 * P * Fmat A4) ^ (m + 1)) 2 2 =
    ((Fmat A4 * P * Fmat A4) ^ m) 2 2 * P 2 2 + ((Fmat A4 * P * Fmat A4) ^ m) 2 5 * P 5 2 := by
  rw [pow_succ, Matrix.mul_apply, Fintype.sum_eq_add 2 5 (by decide) (fun z hz => by
    rw [Blk_pow hP m 2 z (by revert z; decide), zero_mul]), R_apply, R_apply]
  simp [A4]

theorem r25 (m : ℕ) : ((Fmat A4 * P * Fmat A4) ^ (m + 1)) 2 5 =
    ((Fmat A4 * P * Fmat A4) ^ m) 2 2 * P 2 5 + ((Fmat A4 * P * Fmat A4) ^ m) 2 5 * P 5 5 := by
  rw [pow_succ, Matrix.mul_apply, Fintype.sum_eq_add 2 5 (by decide) (fun z hz => by
    rw [Blk_pow hP m 2 z (by revert z; decide), zero_mul]), R_apply, R_apply]
  simp [A4]

theorem K13 (m : ℕ) : K A4 P m 1 3 = P 1 2 * ((Fmat A4 * P * Fmat A4) ^ m) 2 2 * P 2 3 := by
  rw [K_apply _ _ _ (by decide) (by decide), hf]
  have B := Blk_pow hP m
  simp [Finset.sum_insert, hP.1 1 4 (by decide) (by decide), hP.1 1 5 (by decide) (by decide),
    hP.1 0 3 (by decide) (by decide), hP.1 5 3 (by decide) (by decide),
    B 0 2 (by decide), B 0 4 (by decide), B 2 4 (by decide)]

theorem K11 (m : ℕ) : K A4 P m 1 1 = P 1 0 * P 0 0 ^ m * P 0 1 +
    P 1 2 * ((Fmat A4 * P * Fmat A4) ^ m) 2 2 * P 2 1 := by
  rw [K_apply _ _ _ (by decide) (by decide), hf]
  have B := Blk_pow hP m
  simp [Finset.sum_insert, hP.1 1 4 (by decide) (by decide), hP.1 1 5 (by decide) (by decide),
    hP.1 4 1 (by decide) (by decide), hP.1 5 1 (by decide) (by decide),
    B 0 2 (by decide), B 2 0 (by decide), r00 hP m]

theorem K33 (m : ℕ) : K A4 P m 3 3 = P 3 4 * P 4 4 ^ m * P 4 3 +
    P 3 2 * ((Fmat A4 * P * Fmat A4) ^ m) 2 2 * P 2 3 := by
  rw [K_apply _ _ _ (by decide) (by decide), hf]
  have B := Blk_pow hP m
  simp [Finset.sum_insert, hP.1 3 0 (by decide) (by decide), hP.1 3 5 (by decide) (by decide),
    hP.1 0 3 (by decide) (by decide), hP.1 5 3 (by decide) (by decide),
    B 2 4 (by decide), B 4 2 (by decide), r44 hP m]
  ring

end entries
end PentaSun

namespace PentaSun
open HMMGen

/-- The key uniqueness step: `a pᵐ + b cₘ` (`m ≤ 3`) determines `a > 0`, `p`, `b`
when `c` is the `(1,1)`-entry sequence of a `2 × 2` block with positive off-diagonal
product `x` (the block's eigenvalues interlace its corner entry `t`). -/
theorem decomp_unique {a p b a' p' b' t x w : ℝ} (ha : 0 < a) (ha' : 0 < a') (hx : 0 < x)
    (c : ℕ → ℝ) (c0 : c 0 = 1) (c1 : c 1 = t) (c2 : c 2 = t ^ 2 + x)
    (c3 : c 3 = t ^ 3 + 2 * t * x + x * w)
    (h : ∀ m, m ≤ 3 → a * p ^ m + b * c m = a' * p' ^ m + b' * c m) :
    a = a' ∧ p = p' ∧ b = b' := by
  have E0 := h 0 (by norm_num); have E1 := h 1 (by norm_num)
  have E2 := h 2 (by norm_num); have E3 := h 3 (by norm_num)
  rw [c0] at E0; rw [c1] at E1; rw [c2] at E2; rw [c3] at E3
  simp only [pow_zero, pow_one, mul_one] at E0 E1
  have T0 : a * (p ^ 2 - (t + w) * p + (t * w - x)) =
      a' * (p' ^ 2 - (t + w) * p' + (t * w - x)) := by
    linear_combination E2 - (t + w) * E1 + (t * w - x) * E0
  have T1 : a * p * (p ^ 2 - (t + w) * p + (t * w - x)) =
      a' * p' * (p' ^ 2 - (t + w) * p' + (t * w - x)) := by
    linear_combination E3 - (t + w) * E2 + (t * w - x) * E1
  have T2 : a * (p ^ 2 - (t + w) * p + (t * w - x)) * (p - p') = 0 := by
    linear_combination T1 - p' * T0
  -- the case p = p'
  have same : p = p' → a = a' ∧ p = p' ∧ b = b' := by
    intro hp; subst hp
    have h1 : (b - b') * (t - p) = 0 := by linear_combination E1 - p * E0
    have h2 : (b - b') * (t ^ 2 + x - p ^ 2) = 0 := by linear_combination E2 - p ^ 2 * E0
    have hb : b = b' := by
      rcases mul_eq_zero.1 h1 with h | h
      · linarith
      · have : t = p := by linarith
        subst this
        have : (b - b') * x = 0 := by linear_combination h2
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
    exact ⟨by linarith, rfl, hb⟩
  rcases mul_eq_zero.1 T2 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · -- p is a root; so is p'
      have h5 : a' * (p' ^ 2 - (t + w) * p' + (t * w - x)) = 0 := by rw [← T0, h4, mul_zero]
      have h6 : p' ^ 2 - (t + w) * p' + (t * w - x) = 0 := by
        rcases mul_eq_zero.1 h5 with h | h
        · linarith
        · exact h
      by_cases hp : p = p'
      · exact same hp
      · exfalso
        have hs : p + p' = t + w := by
          have : (p - p') * (p + p' - (t + w)) = 0 := by linear_combination h4 - h6
          rcases mul_eq_zero.1 this with h | h
          · exact absurd (by linarith) hp
          · linarith
        have hprod : (p - t) * (p' - t) = -x := by
          have : p * p' = t * w - x := by linear_combination (-1) * h4 + p * hs
          linear_combination this - t * hs
        have hE : a * (p - t) = a' * (p' - t) := by linear_combination E1 - t * E0
        have : a' * (p' - t) ^ 2 = -(a * x) := by linear_combination a * hprod - (p' - t) * hE
        nlinarith [mul_nonneg ha'.le (sq_nonneg (p' - t)), mul_pos ha hx]
  · exact same (by linarith)

theorem rowsum_on {P : Matrix (Fin 10) (Fin 10) ℝ} (hP : IsPenta P) (i : Fin 10)
    (Si : Finset (Fin 10)) (h : ∀ j, j ∉ Si → i ≠ j ∧ adj i j = false) :
    ∑ j ∈ Si, P i j = 1 := by
  rw [← hP.2.2 i]
  exact sum_subset (subset_univ _) (fun j _ hj => hP.1 i j (h j hj).1 (h j hj).2)

section facts
variable {P : Matrix (Fin 10) (Fin 10) ℝ} (hP : IsPenta P)
include hP
theorem row0 : P 0 0 + P 0 1 = 1 := by
  simpa [Finset.sum_insert] using rowsum_on hP 0 {0, 1} (by decide)
theorem row1 : P 1 0 + P 1 1 + P 1 2 + P 1 6 = 1 := by
  have := rowsum_on hP 1 {0, 1, 2, 6} (by decide)
  simp [Finset.sum_insert] at this; linarith
theorem row2 : P 2 1 + P 2 2 + P 2 3 + P 2 5 = 1 := by
  have := rowsum_on hP 2 {1, 2, 3, 5} (by decide)
  simp [Finset.sum_insert] at this; linarith
theorem row3 : P 3 2 + P 3 3 + P 3 4 + P 3 7 = 1 := by
  have := rowsum_on hP 3 {2, 3, 4, 7} (by decide)
  simp [Finset.sum_insert] at this; linarith
theorem row4 : P 4 3 + P 4 4 = 1 := by
  simpa [Finset.sum_insert] using rowsum_on hP 4 {3, 4} (by decide)
theorem row5 : P 5 2 + P 5 5 = 1 := by
  simpa [Finset.sum_insert] using rowsum_on hP 5 {2, 5} (by decide)

theorem c0 : ((Fmat A4 * P * Fmat A4) ^ 0) 2 2 = 1 := by simp
theorem c1 : ((Fmat A4 * P * Fmat A4) ^ 1) 2 2 = P 2 2 := by
  rw [r22 hP 0]; simp
theorem e1 : ((Fmat A4 * P * Fmat A4) ^ 1) 2 5 = P 2 5 := by
  rw [r25 hP 0]; simp
theorem c2 : ((Fmat A4 * P * Fmat A4) ^ 2) 2 2 = P 2 2 ^ 2 + P 2 5 * P 5 2 := by
  rw [r22 hP 1, c1 hP, e1 hP]; ring
theorem c3 : ((Fmat A4 * P * Fmat A4) ^ 3) 2 2 =
    P 2 2 ^ 3 + 2 * P 2 2 * (P 2 5 * P 5 2) + (P 2 5 * P 5 2) * P 5 5 := by
  rw [r22 hP 2, c2 hP, r25 hP 1, c1 hP, e1 hP]; ring
end facts

/-- **Burgarth's penta-sun conjecture.** Every Markov chain with graph `H₅` is
uniquely identified by the observations on the two states `{9, 10}` (ours `{8, 9}`),
although the zero forcing number of `H₅` is `3`. -/
theorem identifiable {P Q : Matrix (Fin 10) (Fin 10) ℝ} (hP : IsPenta P) (hQ : IsPenta Q)
    (hD : SameData {8, 9} P Q) : P = Q := by
  have hD4 := reduce hP hQ hD
  have d1 : ∀ i ∈ A4, ∀ j ∈ A4, P i j = Q i j := fun i hi j hj => by
    simpa using hD4 1 i hi j hj
  have k13 : ∀ m, P 1 2 * ((Fmat A4 * P * Fmat A4) ^ m) 2 2 * P 2 3 =
      Q 1 2 * ((Fmat A4 * Q * Fmat A4) ^ m) 2 2 * Q 2 3 := fun m => by
    rw [← K13 hP, ← K13 hQ, K_eq hD4]
  have k11 : ∀ m, P 1 0 * P 0 0 ^ m * P 0 1 + P 1 2 * ((Fmat A4 * P * Fmat A4) ^ m) 2 2 * P 2 1 =
      Q 1 0 * Q 0 0 ^ m * Q 0 1 + Q 1 2 * ((Fmat A4 * Q * Fmat A4) ^ m) 2 2 * Q 2 1 := fun m => by
    rw [← K11 hP, ← K11 hQ, K_eq hD4]
  have k33 : ∀ m, P 3 4 * P 4 4 ^ m * P 4 3 + P 3 2 * ((Fmat A4 * P * Fmat A4) ^ m) 2 2 * P 2 3 =
      Q 3 4 * Q 4 4 ^ m * Q 4 3 + Q 3 2 * ((Fmat A4 * Q * Fmat A4) ^ m) 2 2 * Q 2 3 := fun m => by
    rw [← K33 hP, ← K33 hQ, K_eq hD4]
  have pos : ∀ (R : Matrix (Fin 10) (Fin 10) ℝ), IsPenta R → ∀ i j, adj i j = true → 0 < R i j :=
    fun R hR => hR.2.1
  have p12 := pos P hP 1 2 rfl; have q12 := pos Q hQ 1 2 rfl
  have p23 := pos P hP 2 3 rfl; have q23 := pos Q hQ 2 3 rfl
  have p25 := pos P hP 2 5 rfl; have q25 := pos Q hQ 2 5 rfl
  have p52 := pos P hP 5 2 rfl; have q52 := pos Q hQ 5 2 rfl
  have p10 := pos P hP 1 0 rfl; have q10 := pos Q hQ 1 0 rfl
  have p01 := pos P hP 0 1 rfl; have q01 := pos Q hQ 0 1 rfl
  have p21 := pos P hP 2 1 rfl; have q21 := pos Q hQ 2 1 rfl
  have p34 := pos P hP 3 4 rfl; have q34 := pos Q hQ 3 4 rfl
  have p43 := pos P hP 4 3 rfl; have q43 := pos Q hQ 4 3 rfl
  have p32 := pos P hP 3 2 rfl; have q32 := pos Q hQ 3 2 rfl
  -- the 2 × 2 block {2, 5}
  have g0 := k13 0; rw [c0 hP, c0 hQ] at g0
  have g1 := k13 1; rw [c1 hP, c1 hQ] at g1
  have g2 := k13 2; rw [c2 hP, c2 hQ] at g2
  have g3 := k13 3; rw [c3 hP, c3 hQ] at g3
  have hg : P 1 2 * P 2 3 = Q 1 2 * Q 2 3 := by linarith
  have hgpos : 0 < P 1 2 * P 2 3 := mul_pos p12 p23
  have e22 : P 2 2 = Q 2 2 := by
    apply mul_left_cancel₀ hgpos.ne'
    linear_combination g1 - Q 2 2 * hg
  have ex : P 2 5 * P 5 2 = Q 2 5 * Q 5 2 := by
    apply mul_left_cancel₀ hgpos.ne'
    linear_combination g2 - (Q 2 2 ^ 2 + Q 2 5 * Q 5 2) * hg -
      P 1 2 * P 2 3 * (P 2 2 + Q 2 2) * e22
  have hxpos : 0 < P 2 5 * P 5 2 := mul_pos p25 p52
  have e55 : P 5 5 = Q 5 5 := by
    have : P 1 2 * P 2 3 * (P 2 2 ^ 3 + 2 * P 2 2 * (P 2 5 * P 5 2) + P 2 5 * P 5 2 * P 5 5) =
        Q 1 2 * Q 2 3 * (Q 2 2 ^ 3 + 2 * Q 2 2 * (Q 2 5 * Q 5 2) + Q 2 5 * Q 5 2 * Q 5 5) := by
      linear_combination g3
    rw [← hg, ← e22, ← ex] at this
    have h2 := mul_left_cancel₀ hgpos.ne' this
    have : P 2 5 * P 5 2 * P 5 5 = P 2 5 * P 5 2 * Q 5 5 := by linarith
    exact mul_left_cancel₀ hxpos.ne' this
  have e52 : P 5 2 = Q 5 2 := by linarith [row5 hP, row5 hQ]
  have e25 : P 2 5 = Q 2 5 := by
    rw [e52] at ex; exact mul_right_cancel₀ q52.ne' ex
  -- the c-sequences agree
  have cc : ∀ m, m ≤ 3 → ((Fmat A4 * Q * Fmat A4) ^ m) 2 2 = ((Fmat A4 * P * Fmat A4) ^ m) 2 2 := by
    intro m hm
    interval_cases m
    · rw [c0 hP, c0 hQ]
    · rw [c1 hP, c1 hQ, e22]
    · rw [c2 hP, c2 hQ, e22, e25, e52]
    · rw [c3 hP, c3 hQ, e22, e25, e52, e55]
  -- leaf 0 and the edge 1-2-1
  obtain ⟨ea, ep, eb⟩ := decomp_unique (a := P 1 0 * P 0 1) (p := P 0 0) (b := P 1 2 * P 2 1)
    (a' := Q 1 0 * Q 0 1) (p' := Q 0 0) (b' := Q 1 2 * Q 2 1) (t := P 2 2) (x := P 2 5 * P 5 2)
    (w := P 5 5) (mul_pos p10 p01) (mul_pos q10 q01) hxpos
    (fun m => ((Fmat A4 * P * Fmat A4) ^ m) 2 2) (c0 hP) (c1 hP) (c2 hP) (c3 hP)
    (fun m hm => by have := k11 m; rw [cc m hm] at this; linear_combination this)
  obtain ⟨ea', ep', ed⟩ := decomp_unique (a := P 3 4 * P 4 3) (p := P 4 4) (b := P 3 2 * P 2 3)
    (a' := Q 3 4 * Q 4 3) (p' := Q 4 4) (b' := Q 3 2 * Q 2 3) (t := P 2 2) (x := P 2 5 * P 5 2)
    (w := P 5 5) (mul_pos p34 p43) (mul_pos q34 q43) hxpos
    (fun m => ((Fmat A4 * P * Fmat A4) ^ m) 2 2) (c0 hP) (c1 hP) (c2 hP) (c3 hP)
    (fun m hm => by have := k33 m; rw [cc m hm] at this; linear_combination this)
  -- row 2 gives the split of the products
  have hu : P 2 1 + P 2 3 = Q 2 1 + Q 2 3 := by linarith [row2 hP, row2 hQ]
  have e12 : P 1 2 = Q 1 2 := by
    have : P 1 2 * (P 2 1 + P 2 3) = Q 1 2 * (P 2 1 + P 2 3) := by
      linear_combination eb + hg - Q 1 2 * hu
    exact mul_right_cancel₀ (by linarith) this
  have e21 : P 2 1 = Q 2 1 := by rw [e12] at eb; exact mul_left_cancel₀ q12.ne' eb
  have e23 : P 2 3 = Q 2 3 := by rw [e12] at hg; exact mul_left_cancel₀ q12.ne' hg
  have e32 : P 3 2 = Q 3 2 := by rw [e23] at ed; exact mul_right_cancel₀ q23.ne' ed
  have e11 := d1 1 (by decide) 1 (by decide)
  have e16 := d1 1 (by decide) 6 (by decide)
  have e33 := d1 3 (by decide) 3 (by decide)
  have e37 := d1 3 (by decide) 7 (by decide)
  have e10 : P 1 0 = Q 1 0 := by linarith [row1 hP, row1 hQ]
  have e01 : P 0 1 = Q 0 1 := by rw [e10] at ea; exact mul_left_cancel₀ q10.ne' ea
  have e34 : P 3 4 = Q 3 4 := by linarith [row3 hP, row3 hQ]
  have e43 : P 4 3 = Q 4 3 := by rw [e34] at ea'; exact mul_left_cancel₀ q34.ne' ea'
  -- all entries
  have hz : ∀ i j, i ≠ j → adj i j = false → P i j = Q i j := fun i j h1 h2 => by
    rw [hP.1 i j h1 h2, hQ.1 i j h1 h2]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hz _ _ (by decide) (by decide)
    | exact d1 _ (by decide) _ (by decide)
    | assumption

#print axioms HMMCycle.conjecture_false
#print axioms HMMCycle.identifies_iff
#print axioms HMMCycle.card_bound
#print axioms PentaSun.identifiable
