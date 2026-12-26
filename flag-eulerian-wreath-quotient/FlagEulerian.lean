import Mathlib
open Polynomial Finset

namespace FlagEulerian

/-- number of descents of the word `w 0, …, w n` -/
def des {n : ℕ} (w : Fin (n + 1) → ℕ) : ℕ := ∑ i : Fin n, if w i.succ < w i.castSucc then 1 else 0

/-- the Eulerian polynomial of `S_{n+1}` -/
noncomputable def A (n : ℕ) : ℕ[X] := ∑ w : Equiv.Perm (Fin (n + 1)), X ^ des (fun i => (w i : ℕ))

/-- the flag descent number -/
def fdes {n α : ℕ} (w : Equiv.Perm (Fin (n + 1))) (c : Fin (n + 1) → Fin α) : ℕ :=
  α * #{i : Fin n | c i.castSucc = c i.succ ∧ w i.succ < w i.castSucc}
    + α * #{i : Fin n | c i.castSucc < c i.succ} + (c 0 : ℕ)

/-- the flag Eulerian polynomial of `Z_α ≀ S_{n+1}` modulo the scalars -/
noncomputable def F (n α : ℕ) [NeZero α] : ℕ[X] :=
  ∑ w : Equiv.Perm (Fin (n + 1)), ∑ c : Fin (n + 1) → Fin α with c (Fin.last n) = 0, X ^ fdes w c

lemma step (α : ℕ) (b : Fin α) (d : Prop) [Decidable d] :
    ∑ a : Fin α, (X : ℕ[X]) ^ (α * (if a = b ∧ d then 1 else 0) + α * (if a < b then 1 else 0) + (a : ℕ))
      = X ^ ((b : ℕ) + if d then 1 else 0) * ∑ i ∈ range α, X ^ i := by
  obtain ⟨b, hb⟩ := b
  have e : ∑ a : Fin α, (X : ℕ[X]) ^ (α * (if a = ⟨b, hb⟩ ∧ d then 1 else 0)
        + α * (if a < ⟨b, hb⟩ then 1 else 0) + (a : ℕ))
      = ∑ a ∈ range α, (X : ℕ[X]) ^ (α * (if a = b ∧ d then 1 else 0)
        + α * (if a < b then 1 else 0) + a) := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => (X : ℕ[X]) ^ (α * (if a = b ∧ d then 1 else 0)
        + α * (if a < b then 1 else 0) + a))]
    refine sum_congr rfl fun a _ => ?_
    simp only [Fin.ext_iff, Fin.lt_def]
  rw [e]
  obtain ⟨m, rfl⟩ : ∃ m, α = b + 1 + m := ⟨α - (b + 1), by omega⟩
  simp only
  rw [sum_range_add, sum_range_succ]
  have h1 : ∑ x ∈ range b, (X : ℕ[X]) ^ ((b + 1 + m) * (if x = b ∧ d then 1 else 0)
      + (b + 1 + m) * (if x < b then 1 else 0) + x) = ∑ x ∈ range b, X ^ (b + 1 + m + x) := by
    refine sum_congr rfl fun x hx => ?_
    have := mem_range.1 hx
    simp [this, this.ne]
  have h2 : ∑ x ∈ range m, (X : ℕ[X]) ^ ((b + 1 + m) * (if b + 1 + x = b ∧ d then 1 else 0)
      + (b + 1 + m) * (if b + 1 + x < b then 1 else 0) + (b + 1 + x)) = ∑ x ∈ range m, X ^ (b + 1 + x) := by
    refine sum_congr rfl fun x hx => ?_
    simp [show ¬ (b + 1 + x = b) by omega, show ¬ (b + 1 + x < b) by omega]
  rw [h1, h2]
  have h3 : ∑ i ∈ range (b + 1 + m), (X : ℕ[X]) ^ (b + 1 + i)
      = ∑ x ∈ range m, X ^ (b + 1 + x) + ∑ x ∈ range (b + 1), X ^ (b + 1 + m + x) := by
    rw [show b + 1 + m = m + (b + 1) by omega, sum_range_add]
    congr 1; refine sum_congr rfl fun x _ => ?_
    congr 1; omega
  have h4 : ∑ i ∈ range (b + 1 + m), (X : ℕ[X]) ^ (b + i)
      = X ^ b + ∑ x ∈ range m, X ^ (b + 1 + x) + ∑ x ∈ range b, X ^ (b + 1 + m + x) := by
    rw [show b + 1 + m = (1 + m) + b by omega, sum_range_add, sum_range_add]
    simp only [sum_range_one, add_zero]
    congr 1
    · congr 1; refine sum_congr rfl fun x _ => ?_
      congr 1; omega
    · refine sum_congr rfl fun x _ => ?_
      congr 1; omega
  by_cases hd : d
  · simp only [hd, if_true, and_true, lt_irrefl, if_false, mul_one, mul_zero, add_zero]
    rw [mul_sum]; simp only [← pow_add]
    rw [h3, sum_range_succ]; ring
  · simp only [hd, if_false, and_false, lt_irrefl, mul_zero, add_zero, zero_add]
    rw [mul_sum]; simp only [← pow_add]
    rw [h4]; ring

/-- summing over the colours alone, for a fixed descent pattern `d` -/
lemma colours (α : ℕ) [NeZero α] : ∀ (n : ℕ) (d : Fin n → Prop) [DecidablePred d],
    ∑ c : Fin (n + 1) → Fin α with c (Fin.last n) = 0,
      (X : ℕ[X]) ^ (α * (∑ i : Fin n, if c i.castSucc = c i.succ ∧ d i then 1 else 0)
        + α * (∑ i : Fin n, if c i.castSucc < c i.succ then 1 else 0) + (c 0 : ℕ))
      = X ^ (∑ i : Fin n, if d i then 1 else 0) * (∑ i ∈ range α, X ^ i) ^ n
  | 0, d, _ => by
      rw [sum_filter, ← (Equiv.funUnique (Fin 1) (Fin α)).symm.sum_comp]
      simp [Finset.sum_ite_eq']
  | n + 1, d, _ => by
      have ih := colours α n (fun i => d i.succ)
      rw [sum_filter] at ih ⊢
      rw [← (Fin.consEquiv (fun _ => Fin α)).sum_comp, Fintype.sum_prod_type, sum_comm]
      have key : ∀ c : Fin (n + 1) → Fin α, ∑ a : Fin α,
          (if (Fin.consEquiv (fun _ => Fin α)) (a, c) (Fin.last (n + 1)) = 0 then
            (X : ℕ[X]) ^ (α * (∑ i : Fin (n + 1), if (Fin.consEquiv (fun _ => Fin α)) (a, c) i.castSucc
                = (Fin.consEquiv (fun _ => Fin α)) (a, c) i.succ ∧ d i then 1 else 0)
              + α * (∑ i : Fin (n + 1), if (Fin.consEquiv (fun _ => Fin α)) (a, c) i.castSucc
                < (Fin.consEquiv (fun _ => Fin α)) (a, c) i.succ then 1 else 0)
              + ((Fin.consEquiv (fun _ => Fin α)) (a, c) 0 : ℕ)) else 0)
          = (if c (Fin.last n) = 0 then
            (X : ℕ[X]) ^ (α * (∑ i : Fin n, if c i.castSucc = c i.succ ∧ d i.succ then 1 else 0)
              + α * (∑ i : Fin n, if c i.castSucc < c i.succ then 1 else 0) + (c 0 : ℕ)) else 0)
            * (X ^ (if d 0 then 1 else 0) * ∑ i ∈ range α, X ^ i) := by
        intro c
        have hl : ∀ a, (Fin.consEquiv (fun _ : Fin (n + 2) => Fin α)) (a, c) (Fin.last (n + 1)) = c (Fin.last n) :=
          fun a => rfl
        by_cases h : c (Fin.last n) = 0
        · simp only [hl, h, if_true, Fin.sum_univ_succ (n := n)]
          have hs := step α (c 0) (d 0)
          set P := ∑ i : Fin n, if c i.castSucc = c i.succ ∧ d i.succ then 1 else 0 with hP
          set Q := ∑ i : Fin n, if c i.castSucc < c i.succ then 1 else 0 with hQ
          calc _ = ∑ a : Fin α, (X : ℕ[X]) ^ (α * P + α * Q) * X ^ (α * (if a = c 0 ∧ d 0 then 1 else 0)
                + α * (if a < c 0 then 1 else 0) + (a : ℕ)) := by
                refine sum_congr rfl fun a _ => ?_
                rw [← pow_add]; congr 1
                change α * ((if a = c 0 ∧ d 0 then 1 else 0) + P) + α * ((if a < c 0 then 1 else 0) + Q) + (a : ℕ) = _
                ring
            _ = _ := by rw [← mul_sum, hs]; ring
        · simp [hl, h]
      rw [sum_congr rfl fun c _ => key c, ← sum_mul, ih, Fin.sum_univ_succ]
      ring

/-- **Theorem.** `F = A · (1 + x + ⋯ + x^{α-1})^{n-1}` (the degree of the symmetric group is `n + 1`). -/
theorem factorisation (n α : ℕ) [NeZero α] : F n α = A n * (∑ i ∈ range α, X ^ i) ^ n := by
  unfold F A
  rw [sum_mul]
  refine sum_congr rfl fun w _ => ?_
  have := colours α n (fun i => w i.succ < w i.castSucc)
  simp only [fdes, des, card_filter, ← Fin.lt_def]
  exact this

/-! ### Symmetry and unimodality -/

/-- symmetric about `N / 2`, and weakly increasing towards the centre -/
def SU (N : ℤ) (a : ℤ → ℕ) : Prop := (∀ z, a (N - z) = a z) ∧ ∀ x y, x ≤ y → x + y ≤ N → a x ≤ a y

/-- coefficients of a polynomial, extended by zero to negative indices -/
noncomputable def cf (p : ℕ[X]) (z : ℤ) : ℕ := if 0 ≤ z then p.coeff z.toNat else 0

lemma cf_nat (p : ℕ[X]) (k : ℕ) : cf p k = p.coeff k := by simp [cf]

lemma cf_mul_X_pow (p : ℕ[X]) (i : ℕ) (z : ℤ) : cf (p * X ^ i) z = cf p (z - i) := by
  unfold cf
  by_cases h : 0 ≤ z
  · rw [if_pos h, coeff_mul_X_pow']
    by_cases h' : i ≤ z.toNat
    · rw [if_pos h', if_pos (by omega)]; congr 1; omega
    · rw [if_neg h', if_neg (by omega)]
  · rw [if_neg h, if_neg (by omega)]

lemma cf_sum {ι : Type*} (s : Finset ι) (p : ι → ℕ[X]) (z : ℤ) : cf (∑ i ∈ s, p i) z = ∑ i ∈ s, cf (p i) z := by
  unfold cf; split_ifs <;> simp [finsetSum_coeff]

lemma cf_geom (p : ℕ[X]) (α : ℕ) (z : ℤ) :
    cf (p * ∑ i ∈ range α, X ^ i) z = ∑ i ∈ range α, cf p (z - i) := by
  rw [mul_sum, cf_sum]; exact sum_congr rfl fun i _ => cf_mul_X_pow p i z

lemma SU_of_step {N : ℤ} {a : ℤ → ℕ} (h1 : ∀ z, a (N - z) = a z) (h2 : ∀ x, 2 * x + 1 < N → a x ≤ a (x + 1)) :
    SU N a := by
  replace h2 : ∀ x, 2 * x + 1 ≤ N → a x ≤ a (x + 1) := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · exact h2 x h
    · rw [← h1 x, show N - x = x + 1 by omega]
  have key : ∀ (m : ℕ) (x : ℤ), 2 * (x + m) ≤ N + 1 → a x ≤ a (x + m) := by
    intro m
    induction m with
    | zero => intro x _; simp
    | succ m ih =>
      intro x hx
      push_cast at hx ⊢
      have := ih x (by omega)
      have h3 := h2 (x + m) (by omega)
      rw [← add_assoc]; exact this.trans h3
  refine ⟨h1, fun x y hxy hs => ?_⟩
  by_cases h : 2 * y ≤ N + 1
  · have := key (y - x).toNat x (by omega)
    rwa [show x + ((y - x).toNat : ℤ) = y by omega] at this
  · rw [← h1 y]
    have := key (N - y - x).toNat x (by omega)
    rwa [show x + ((N - y - x).toNat : ℤ) = N - y by omega] at this

lemma SU_geom {N : ℤ} {p : ℕ[X]} (h : SU N (cf p)) (α : ℕ) (hα : 0 < α) :
    SU (N + (α - 1)) (cf (p * ∑ i ∈ range α, X ^ i)) := by
  refine SU_of_step (fun z => ?_) fun x hx => ?_
  · rw [cf_geom, cf_geom, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [← h.1 (z - i)]; congr 1
    omega
  · rw [cf_geom, cf_geom]
    obtain ⟨m, rfl⟩ : ∃ m, α = m + 1 := ⟨α - 1, by omega⟩
    rw [sum_range_succ, sum_range_succ' (fun i : ℕ => cf p (x + 1 - i))]
    have e : ∀ i : ℕ, cf p (x + 1 - ((i + 1 : ℕ) : ℤ)) = cf p (x - i) := fun i => by congr 1; push_cast; ring
    simp only [e]
    have := h.2 (x - m) (x + 1 - (0 : ℕ)) (by push_cast; omega) (by push_cast at hx ⊢; omega)
    omega

lemma SU_geom_pow {N : ℤ} {p : ℕ[X]} (h : SU N (cf p)) (α : ℕ) (hα : 0 < α) (n : ℕ) :
    SU (N + n * (α - 1)) (cf (p * (∑ i ∈ range α, X ^ i) ^ n)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := SU_geom ih α hα
    rw [mul_assoc, ← pow_succ] at this
    convert this using 1; push_cast; ring

/-! ### The Eulerian recurrence, by inserting the largest letter -/

lemma des_cons {n : ℕ} (a : ℕ) (v : Fin (n + 1) → ℕ) :
    des (Fin.cons a v : Fin (n + 2) → ℕ) = (if v 0 < a then 1 else 0) + des v := by
  unfold des; rw [Fin.sum_univ_succ]; rfl

lemma insertion (M : ℕ) : ∀ (n : ℕ) (v : Fin (n + 1) → ℕ), (∀ i, v i < M) →
    des v ≤ n ∧ ∑ p : Fin (n + 2), (X : ℕ[X]) ^ des (Fin.insertNth p M v : Fin (n + 2) → ℕ)
      = (des v + 1 : ℕ) • X ^ des v + (n + 1 - des v : ℕ) • X ^ (des v + 1)
  | 0, v, hv => by
      have h0 : des v = 0 := by simp [des]
      refine ⟨by omega, ?_⟩
      rw [Fin.sum_univ_two, h0]
      have a1 : des (Fin.insertNth (0 : Fin 2) M v : Fin 2 → ℕ) = 1 := by
        rw [Fin.insertNth_zero', des_cons, h0, if_pos (hv 0)]
      have a2 : des (Fin.insertNth (1 : Fin 2) M v : Fin 2 → ℕ) = 0 := by
        have : (Fin.insertNth (1 : Fin 2) M v : Fin 2 → ℕ) 0 = v 0 := rfl
        have h2 : (Fin.insertNth (1 : Fin 2) M v : Fin 2 → ℕ) 1 = M := rfl
        have := hv 0
        simp only [des, Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero]
        exact if_neg (by rw [h2, ‹(Fin.insertNth (1 : Fin 2) M v : Fin 2 → ℕ) 0 = v 0›]; omega)
      rw [a1, a2]; simp [add_comm]
  | n + 1, v, hv => by
      obtain ⟨a, u, rfl⟩ : ∃ a u, v = (Fin.cons a u : Fin (n + 2) → ℕ) := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
      have ha : a < M := hv 0
      have hu : ∀ i, u i < M := fun i => hv i.succ
      obtain ⟨hle, ih⟩ := insertion M n u hu
      have hd := des_cons a u
      refine ⟨by rw [hd]; split_ifs <;> omega, ?_⟩
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      rw [Fin.sum_univ_succ] at ih
      have b0 : des (Fin.insertNth (0 : Fin (n + 3)) M (Fin.cons a u : Fin (n + 2) → ℕ) : Fin (n + 3) → ℕ)
          = 1 + des (Fin.cons a u : Fin (n + 2) → ℕ) := by
        rw [Fin.insertNth_zero', des_cons]; simp [ha]
      have hins : ∀ q : Fin (n + 2), (Fin.insertNth q.succ M (Fin.cons a u : Fin (n + 2) → ℕ) : Fin (n + 3) → ℕ)
          = Fin.cons a (Fin.insertNth q M u : Fin (n + 2) → ℕ) := by
        intro q
        rw [Fin.insertNth_eq_iff]
        refine ⟨by simp, ?_⟩
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [Fin.removeNth]
        · simp [Fin.removeNth, Fin.succ_succAbove_succ]
      have c0 : des (Fin.insertNth (0 : Fin (n + 2)) M u : Fin (n + 2) → ℕ) = 1 + des u := by
        rw [Fin.insertNth_zero', des_cons]; simp [hu 0]
      have b1 : des (Fin.insertNth (0 : Fin (n + 2)).succ M (Fin.cons a u : Fin (n + 2) → ℕ) : Fin (n + 3) → ℕ)
          = 1 + des u := by
        rw [hins, des_cons, c0, Fin.insertNth_zero']
        simp [show ¬ M < a by omega]
      have b2 : ∀ q : Fin (n + 1), des (Fin.insertNth q.succ.succ M (Fin.cons a u : Fin (n + 2) → ℕ) : Fin (n + 3) → ℕ)
          = (if u 0 < a then 1 else 0) + des (Fin.insertNth q.succ M u : Fin (n + 2) → ℕ) := by
        intro q
        rw [hins, des_cons]
        have : (Fin.insertNth q.succ M u : Fin (n + 2) → ℕ) 0 = u 0 := by
          have := Fin.insertNth_apply_succAbove (α := fun _ => ℕ) q.succ M u 0
          rwa [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero q)] at this
        rw [this]
      rw [b0, b1]
      simp only [b2, pow_add]
      rw [c0] at ih
      rw [← mul_sum, hd]
      set S := ∑ q : Fin (n + 1), (X : ℕ[X]) ^ des (Fin.insertNth q.succ M u : Fin (n + 2) → ℕ)
      have hS : S = (des u + 1 : ℕ) • X ^ des u + (n - des u : ℕ) • X ^ (des u + 1) := by
        have h5 : (n + 1 - des u : ℕ) = (n - des u) + 1 := by omega
        refine add_left_cancel (a := (X : ℕ[X]) ^ (1 + des u)) ?_
        rw [ih, h5]
        simp only [nsmul_eq_mul]; push_cast; ring
      rw [hS]
      split_ifs
      · rw [show n + 1 + 1 - (1 + des u) = (n - des u) + 1 by omega]
        simp only [nsmul_eq_mul]; push_cast; ring
      · rw [show n + 1 + 1 - (0 + des u) = (n - des u) + 2 by omega]
        simp only [nsmul_eq_mul]; push_cast; ring

/-- insert the largest letter at position `p` -/
def ins {n : ℕ} (x : Fin (n + 2) × Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 2)) :=
  (finSuccEquiv' x.1).trans ((Equiv.optionCongr x.2).trans (finSuccEquiv' (Fin.last (n + 1))).symm)

lemma ins_self {n : ℕ} (p : Fin (n + 2)) (w : Equiv.Perm (Fin (n + 1))) : ins (p, w) p = Fin.last (n + 1) := by
  simp [ins]

lemma ins_succAbove {n : ℕ} (p : Fin (n + 2)) (w : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ins (p, w) (p.succAbove i) = (w i).castSucc := by
  simp [ins]

lemma ins_bijective {n : ℕ} : Function.Bijective (ins (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨p, w⟩ ⟨q, u⟩ h
    have hp : p = q := by
      have h1 := ins_self p w
      rw [h, ← ins_self q u] at h1
      exact (ins (q, u)).injective h1
    subst hp
    have : w = u := by
      ext i
      have h1 := ins_succAbove p w i
      rw [h, ins_succAbove] at h1
      exact congrArg Fin.val (Fin.castSucc_injective _ h1).symm
    rw [this]
  · simp [Fintype.card_perm, Nat.factorial_succ]

lemma A_succ (n : ℕ) : A (n + 1) = ∑ w : Equiv.Perm (Fin (n + 1)),
    ((des (fun i => (w i : ℕ)) + 1 : ℕ) • X ^ des (fun i => (w i : ℕ))
      + (n + 1 - des (fun i => (w i : ℕ)) : ℕ) • X ^ (des (fun i => (w i : ℕ)) + 1)) := by
  unfold A
  rw [← (Equiv.ofBijective _ (ins_bijective (n := n))).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← (insertion (n + 1) n (fun i => (w i : ℕ)) (fun i => (w i).2)).2]
  refine sum_congr rfl fun p _ => ?_
  congr 2
  symm
  rw [Fin.insertNth_eq_iff]
  refine ⟨?_, ?_⟩
  · change n + 1 = ((ins (p, w) p : Fin (n + 2)) : ℕ); rw [ins_self]; rfl
  · funext i
    change (w i : ℕ) = ((ins (p, w) (p.succAbove i) : Fin (n + 2)) : ℕ)
    rw [ins_succAbove]; rfl

lemma des_le {n : ℕ} (v : Fin (n + 1) → ℕ) : des v ≤ n := by
  unfold des
  calc _ ≤ ∑ _i : Fin n, 1 := sum_le_sum fun i _ => by split_ifs <;> omega
    _ = n := by simp

lemma cf_X_pow (d : ℕ) (z : ℤ) : cf (X ^ d) z = if z = d then 1 else 0 := by
  unfold cf
  rw [coeff_X_pow]
  split_ifs <;> omega

lemma cf_add (p q : ℕ[X]) (z : ℤ) : cf (p + q) z = cf p z + cf q z := by
  unfold cf; split_ifs <;> simp

lemma cf_smul (m : ℕ) (q : ℕ[X]) (z : ℤ) : cf (m • q) z = m * cf q z := by
  unfold cf; split_ifs <;> simp

lemma cf_neg (p : ℕ[X]) (z : ℤ) (h : z < 0) : cf p z = 0 := if_neg (by omega)

/-- the Eulerian recurrence -/
lemma A_rec (n : ℕ) (z : ℤ) :
    (cf (A (n + 1)) z : ℤ) = (z + 1) * cf (A n) z + (n + 2 - z) * cf (A n) (z - 1) := by
  rw [A_succ, A, cf_sum, cf_sum, cf_sum]
  push_cast
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  have hd := des_le (fun i => (w i : ℕ))
  generalize des (fun i => (w i : ℕ)) = d at hd ⊢
  rw [cf_add, cf_smul, cf_smul, cf_X_pow, cf_X_pow, cf_X_pow]
  push_cast [Nat.cast_sub (show d ≤ n + 1 by omega)]
  by_cases h1 : z = d
  · subst h1; simp
  · by_cases h2 : z = d + 1
    · subst h2; simp; ring
    · rw [if_neg h1, if_neg h2, if_neg (by omega)]; simp

theorem A_SU (n : ℕ) : SU n (cf (A n)) := by
  induction n with
  | zero =>
    have : A 0 = X ^ 0 := by simp [A, des]
    rw [this]
    refine ⟨fun z => ?_, fun x y h1 h2 => ?_⟩
    · rw [cf_X_pow, cf_X_pow]; split_ifs <;> simp_all
    · rw [cf_X_pow, cf_X_pow]; push_cast at *; split_ifs <;> omega
  | succ n ih =>
    refine SU_of_step (fun z => ?_) fun x hx => ?_
    · have h1 := A_rec n (((n + 1 : ℕ) : ℤ) - z)
      have h2 := A_rec n z
      have h3 := ih.1 (z - 1)
      have h4 := ih.1 z
      rw [show ((n + 1 : ℕ) : ℤ) - z - 1 = n - z by push_cast; ring, h4,
        show ((n + 1 : ℕ) : ℤ) - z = n - (z - 1) by push_cast; ring, h3] at h1
      rw [show ((n + 1 : ℕ) : ℤ) - z = n - (z - 1) by push_cast; ring]
      zify
      rw [h1, h2]; ring
    · push_cast at hx
      have h1 := A_rec n x
      have h2 := A_rec n (x + 1)
      rw [show x + 1 - 1 = x by ring] at h2
      by_cases hn : x < 0
      · rw [cf_neg _ _ hn]; exact Nat.zero_le _
      have h3 : (cf (A n) x : ℤ) ≤ cf (A n) (x + 1) := by
        exact_mod_cast ih.2 x (x + 1) (by omega) (by omega)
      have h4 : (cf (A n) (x - 1) : ℤ) ≤ cf (A n) x := by
        exact_mod_cast ih.2 (x - 1) x (by omega) (by omega)
      zify
      rw [h1, h2]
      nlinarith [mul_nonneg (show 0 ≤ x + 2 by omega) (sub_nonneg.2 h3),
        mul_nonneg (show 0 ≤ (n : ℤ) + 2 - x by omega) (sub_nonneg.2 h4)]

/-- **Conjecture 4.1 of Hedmark, Hettle and Olsen.** With `N = n + n (α - 1) = n α`, the
coefficients of `F` are palindromic, vanish beyond `N`, increase weakly up to the middle and
decrease weakly afterwards. -/
theorem conjecture (n α : ℕ) [NeZero α] :
    (∀ k ≤ n * α, (F n α).coeff (n * α - k) = (F n α).coeff k) ∧
    (∀ k, n * α < k → (F n α).coeff k = 0) ∧
    (∀ i j, i ≤ j → 2 * j ≤ n * α + 1 → (F n α).coeff i ≤ (F n α).coeff j) ∧
    (∀ i j, i ≤ j → n * α ≤ 2 * i + 1 → (F n α).coeff j ≤ (F n α).coeff i) := by
  have hα : 0 < α := Nat.pos_of_ne_zero (NeZero.ne α)
  have h := SU_geom_pow (A_SU n) α hα n
  rw [← factorisation] at h
  have hN : (n : ℤ) + n * (α - 1) = ((n * α : ℕ) : ℤ) := by push_cast; ring
  rw [hN] at h
  generalize n * α = N at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun i j hij hj => ?_, fun i j hij hi => ?_⟩
  · have := h1 k
    rwa [← Nat.cast_sub hk, cf_nat, cf_nat] at this
  · have := h1 k
    rw [cf_neg _ _ (by omega), cf_nat] at this
    exact this.symm
  · have := h2 i j (by omega) 
    by_cases hs : i + j ≤ N
    · have := h2 i j (by omega) (by omega)
      rwa [cf_nat, cf_nat] at this
    · have : i = j := by omega
      rw [this]
  · by_cases hs : N ≤ i + j
    · have := h2 (N - j) (N - i) (by omega) (by omega)
      rwa [h1, h1, cf_nat, cf_nat] at this
    · have : i = j := by omega
      rw [this]

/-- the closed form in Question 4.2, for every `n` -/
theorem question_4_2 (n : ℕ) : F n 2 = (1 + X) ^ n * A n := by
  rw [factorisation]; simp [sum_range_succ, mul_comm]

end FlagEulerian
#print axioms FlagEulerian.factorisation
#print axioms FlagEulerian.conjecture
#print axioms FlagEulerian.question_4_2
