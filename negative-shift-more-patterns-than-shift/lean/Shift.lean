import Mathlib

open PowerSeries

open Finset BigOperators

namespace SS

/-- Eulerian numbers A m k = #perms of [m] with k-1 descents (A 0 0 = 1). -/
def A : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | m+1, 0 => 0
  | m+1, k+1 => ((k+1 : ℕ) : ℤ) * A m (k+1) + ((m+1 : ℤ) - k) * A m k

/-- `(1-x)^(m+1) * Σ f j x^j`, coefficient k. -/
def T (m : ℕ) (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), (-1 : ℤ)^i * (Nat.choose (m+1) i : ℤ) * f (k - i)

lemma choose_id (m i : ℕ) (k : ℤ) :
    (Nat.choose (m+1+1) (i+1) : ℤ) * (k - (i+1)) =
      k * Nat.choose (m+1) (i+1) + (k - (m+2)) * Nat.choose (m+1) i := by
  have h1 : (Nat.choose (m+1+1) (i+1) : ℤ) = Nat.choose (m+1) (i+1) + Nat.choose (m+1) i := by
    rw [Nat.choose_succ_succ' (m+1) i]; push_cast; ring
  have h2 : ((m+2 : ℕ) : ℤ) * Nat.choose (m+1) i = Nat.choose (m+1+1) (i+1) * ((i+1 : ℕ) : ℤ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (m+1) i
  push_cast at h2
  linear_combination k * h1 + h2

theorem T_rec (m : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    T (m+1) (fun j => (j : ℤ) * f j) (k+1) =
      ((k+1 : ℕ) : ℤ) * T m f (k+1) + ((m+1 : ℤ) - k) * T m f k := by
  unfold T
  rw [Finset.sum_range_succ' _ (k+1), Finset.sum_range_succ' (fun i => (-1 : ℤ)^i * (Nat.choose (m+1) i : ℤ) * f (k + 1 - i)) (k+1)]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have : ∀ i ∈ range (k+1),
      (-1 : ℤ)^(i+1) * (Nat.choose (m+1+1) (i+1) : ℤ) * (fun j : ℕ => (j : ℤ) * f j) (k+1-(i+1))
      = ((k+1 : ℕ) : ℤ) * ((-1 : ℤ)^(i+1) * (Nat.choose (m+1) (i+1) : ℤ) * f (k+1-(i+1)))
        + ((m+1 : ℤ) - k) * ((-1 : ℤ)^i * (Nat.choose (m+1) i : ℤ) * f (k - i)) := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have e1 : k + 1 - (i+1) = k - i := by omega
    simp only [e1]
    have e2 : ((k - i : ℕ) : ℤ) = ((k+1 : ℕ) : ℤ) - (i+1) := by push_cast; omega
    rw [e2]
    have := choose_id m i ((k+1 : ℕ) : ℤ)
    simp only [pow_succ]
    push_cast at this ⊢
    linear_combination (-((-1:ℤ)^i * f (k - i))) * this
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  simp
  ring

lemma A_succ (m k : ℕ) :
    A (m+1) (k+1) = ((k+1 : ℕ) : ℤ) * A m (k+1) + ((m+1 : ℤ) - k) * A m k := rfl

lemma A_zero_left (m : ℕ) : A (m+1) 0 = 0 := rfl

lemma A_eq_zero_of_lt : ∀ (m k : ℕ), m < k → A m k = 0
  | 0, k, h => by simp [A]; omega
  | m+1, 0, h => by omega
  | m+1, k+1, h => by
      rw [A_succ, A_eq_zero_of_lt m (k+1) (by omega), A_eq_zero_of_lt m k (by omega)]; ring

lemma A_nonneg : ∀ (m k : ℕ), 0 ≤ A m k
  | 0, k => by simp only [A]; split_ifs <;> norm_num
  | m+1, 0 => le_refl _
  | m+1, k+1 => by
      rw [A_succ]
      rcases Nat.lt_or_ge m k with h | h
      · rw [A_eq_zero_of_lt m (k+1) (by omega), A_eq_zero_of_lt m k h]; norm_num
      · have h1 := A_nonneg m (k+1); have h2 := A_nonneg m k
        have h3 : (0:ℤ) ≤ (m+1 : ℤ) - k := by
          have : (k:ℤ) ≤ m := by exact_mod_cast h
          linarith
        positivity

/-- number of primitive words of length c over j letters -/
def psi (j c : ℕ) : ℤ := ∑ d ∈ c.divisors, (ArithmeticFunction.moebius d : ℤ) * (j : ℤ)^(c/d)

/-- Q c r k : coefficient k of (1-x)^(c+r+1) Σ_j psi j c * j^r x^j. -/
def Q (c r k : ℕ) : ℤ := T (c+r) (fun j => psi j c * (j : ℤ)^r) k

theorem Q_rec (c r k : ℕ) :
    Q c (r+1) (k+1) = ((k+1 : ℕ) : ℤ) * Q c r (k+1) + (((c+r : ℕ) : ℤ) + 1 - k) * Q c r k := by
  unfold Q
  have h : (fun j : ℕ => psi j c * (j : ℤ)^(r+1)) = (fun j : ℕ => (j : ℤ) * (psi j c * (j : ℤ)^r)) := by
    funext j; ring
  rw [show c + (r+1) = (c+r)+1 by ring, h, T_rec]

lemma Q_zero (c r : ℕ) (hc : 1 ≤ c) : Q c r 0 = 0 := by
  unfold Q T
  simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, Nat.sub_zero, one_mul]
  unfold psi
  rw [Finset.sum_eq_zero (fun d hd => ?_), zero_mul]
  have hd' : 0 < c / d := by
    have h2 : d ≤ c := Nat.divisor_le hd
    exact Nat.div_pos h2 (Nat.pos_of_mem_divisors hd)
  simp [zero_pow (Nat.pos_iff_ne_zero.mp hd')]

/-- The base properties (the single-cycle case, r = 0) propagate to all r. -/
theorem Q_props (c : ℕ) (hc : 3 ≤ c)
    (base : ∀ j, 0 ≤ Q c 0 j ∧ Q c 0 j ≤ c * A c j ∧ ((j < 2 ∨ c - 1 < j) → Q c 0 j = 0)) :
    ∀ r j, 0 ≤ Q c r j ∧ Q c r j ≤ c * A (c+r) j ∧ ((j < 2 ∨ c + r - 1 < j) → Q c r j = 0) := by
  intro r
  induction r with
  | zero => simpa using base
  | succ r ih =>
    intro j
    cases j with
    | zero =>
      refine ⟨by rw [Q_zero c _ (by omega)], ?_, fun _ => Q_zero c _ (by omega)⟩
      rw [Q_zero c _ (by omega)]; have := A_nonneg (c+(r+1)) 0; positivity
    | succ k =>
      rw [Q_rec]
      obtain ⟨a1, a2, a3⟩ := ih (k+1)
      obtain ⟨b1, b2, b3⟩ := ih k
      rcases Nat.lt_or_ge (c+r) k with h | h
      · -- beyond the support
        have e1 : Q c r (k+1) = 0 := a3 (Or.inr (by omega))
        have e2 : Q c r k = 0 := b3 (Or.inr (by omega))
        rw [e1, e2]
        refine ⟨by norm_num, ?_, fun _ => by norm_num⟩
        have := A_nonneg (c+(r+1)) (k+1); simp; positivity
      · have hf : (0:ℤ) ≤ ((c+r : ℕ) : ℤ) + 1 - k := by
          have : (k:ℤ) ≤ ((c+r : ℕ) : ℤ) := by exact_mod_cast h
          linarith
        refine ⟨by positivity, ?_, ?_⟩
        · rw [show c + (r+1) = (c+r)+1 by ring, A_succ]
          have : ((c+r : ℕ) : ℤ) + 1 - k = ((c + r : ℕ) + 1 : ℤ) - k := by push_cast; ring
          calc ((k+1 : ℕ) : ℤ) * Q c r (k+1) + (((c+r : ℕ) : ℤ) + 1 - k) * Q c r k
              ≤ ((k+1 : ℕ) : ℤ) * (c * A (c+r) (k+1)) + (((c+r : ℕ) : ℤ) + 1 - k) * (c * A (c+r) k) := by
                gcongr
            _ = c * (((k+1 : ℕ) : ℤ) * A (c+r) (k+1) + (((c+r : ℕ) : ℤ) + 1 - k) * A (c+r) k) := by ring
            _ = _ := by push_cast; ring
        · intro hj
          rcases hj with hj | hj
          · have : k = 0 := by omega
            subst this
            rw [b3 (Or.inl (by omega)), a3 (Or.inl (by omega))]; ring
          · rw [a3 (Or.inr (by omega)), b3 (Or.inr (by omega))]; ring

/-- Path lemma. -/
theorem path (m j : ℕ) (hj : 2 ≤ j) (hjm : j + 1 ≤ m) :
    ∀ s t, (Nat.choose s t : ℤ) * 2^s * A m j ≤ A (m+s) (j+t) := by
  intro s
  induction s with
  | zero =>
    intro t; cases t with
    | zero => simp
    | succ t => simp; exact A_nonneg _ _
  | succ s ih =>
    intro t
    have hA := A_nonneg m j
    cases t with
    | zero =>
      have := ih 0
      rw [show m + (s+1) = (m+s)+1 by ring, show j + 0 = (j-1)+1 by omega, A_succ]
      have h1 := A_nonneg (m+s) (j-1)
      have h2 : (0:ℤ) ≤ ((m+s : ℕ) : ℤ) + 1 - (j-1 : ℕ) := by
        have : ((j-1 : ℕ) : ℤ) ≤ ((m+s : ℕ) : ℤ) := by exact_mod_cast (by omega : j - 1 ≤ m + s)
        linarith
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero] at this ⊢
      rw [show j - 1 + 1 = j by omega] at *
      have h3 : (2:ℤ) ≤ ((j : ℕ) : ℤ) := by exact_mod_cast hj
      have h4 : (0:ℤ) ≤ 2^s * A m j := by positivity
      push_cast at h2 ⊢
      have q1 : 2 * (2^s * A m j) ≤ (j:ℤ) * A (m+s) j := mul_le_mul h3 this h4 (by linarith)
      have q2 := mul_nonneg h2 h1
      rw [pow_succ]
      nlinarith
    | succ t =>
      rcases Nat.lt_or_ge (s+1) (t+1) with hts | hts
      · rw [Nat.choose_eq_zero_of_lt hts]; simp; exact A_nonneg _ _
      · have i1 := ih (t+1)
        have i2 := ih t
        rw [show m + (s+1) = (m+s)+1 by ring, show j + (t+1) = (j+t)+1 by ring, A_succ,
          Nat.choose_succ_succ' s t]
        have f1 : (2:ℤ) ≤ ((j+t+1 : ℕ) : ℤ) := by push_cast; omega
        have f2 : (2:ℤ) ≤ ((m+s : ℕ) : ℤ) + 1 - ((j+t : ℕ) : ℤ) := by push_cast; omega
        have g1 := A_nonneg (m+s) (j+t+1)
        have g2 := A_nonneg (m+s) (j+t)
        have p1 : (0:ℤ) ≤ (Nat.choose s (t+1) : ℤ) * 2^s * A m j := by positivity
        have p2 : (0:ℤ) ≤ (Nat.choose s t : ℤ) * 2^s * A m j := by positivity
        rw [show j + (t+1) = j+t+1 by ring] at i1
        have q1 : 2 * ((Nat.choose s (t+1) : ℤ) * 2^s * A m j) ≤ ((j+t+1 : ℕ) : ℤ) * A (m+s) (j+t+1) :=
          mul_le_mul f1 i1 p1 (by linarith)
        have q2 : 2 * ((Nat.choose s t : ℤ) * 2^s * A m j) ≤ (((m+s : ℕ) : ℤ) + 1 - ((j+t : ℕ) : ℤ)) * A (m+s) (j+t) :=
          mul_le_mul f2 i2 p2 (by linarith)
        push_cast at q1 q2 ⊢
        rw [pow_succ]
        nlinarith



/-- Σ_{i odd, 1 ≤ i ≤ c-2} 1/i ≤ (c+3)/6. -/
lemma harm_odd (c : ℕ) :
    ∑ i ∈ (Icc 1 (c-2)).filter Odd, (1 : ℚ) / i ≤ ((c : ℚ) + 3) / 6 := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rcases Nat.lt_or_ge c 5 with h | h
    · interval_cases c <;> first
        | (simp; done)
        | (norm_num [Finset.sum_filter, Finset.sum_Icc_succ_top]; done)
        | (rw [show (Icc 1 (4-2)).filter Odd = {1} by decide]; norm_num)
        | (rw [show (Icc 1 (3-2)).filter Odd = {1} by decide]; norm_num)
    · have hs : (Icc 1 (c-2)).filter Odd =
          ((Icc 1 (c-4)).filter Odd) ∪ ((Icc (c-3) (c-2)).filter Odd) := by
        rw [← Finset.filter_union]; congr 1
        ext x; simp only [mem_Icc, mem_union]; omega
      have hd : Disjoint ((Icc 1 (c-4)).filter Odd) ((Icc (c-3) (c-2)).filter Odd) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_filter, mem_Icc] at h1 h2
        obtain ⟨⟨_, h12⟩, _⟩ := h1; obtain ⟨⟨h21, _⟩, _⟩ := h2; omega
      rw [hs, sum_union hd]
      have h1 := ih (c-2) (by omega)
      have e : ((c-2 : ℕ) : ℚ) = (c:ℚ) - 2 := by push_cast [show 2 ≤ c by omega]; ring
      rw [e, show c - 2 - 2 = c - 4 by omega] at h1
      have h2 : ∑ i ∈ (Icc (c-3) (c-2)).filter Odd, (1 : ℚ) / i ≤ 1/3 := by
        have hcard : ((Icc (c-3) (c-2)).filter Odd).card ≤ 1 := by
          rw [Finset.card_le_one]; intro a ha b hb
          simp only [mem_filter, mem_Icc] at ha hb
          obtain ⟨⟨_, _⟩, ⟨x, hx⟩⟩ := ha; obtain ⟨⟨_, _⟩, ⟨y, hy⟩⟩ := hb; omega
        calc ∑ i ∈ (Icc (c-3) (c-2)).filter Odd, (1 : ℚ) / i
            ≤ ∑ i ∈ (Icc (c-3) (c-2)).filter Odd, (1 : ℚ) / 3 := by
              apply sum_le_sum; intro i hi; simp only [mem_filter, mem_Icc] at hi
              obtain ⟨⟨hi1, _⟩, ⟨x, hx⟩⟩ := hi
              have : (3:ℚ) ≤ i := by exact_mod_cast (by omega : 3 ≤ i)
              gcongr
          _ = ((Icc (c-3) (c-2)).filter Odd).card * (1/3 : ℚ) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ 1 * (1/3) := by gcongr; exact_mod_cast hcard
          _ = 1/3 := by ring
      linarith

/-- telescoping potential -/
def F (c : ℕ) : ℚ := 8 * (9 * (c:ℚ)^3 + 36 * c^2 + 57 * c + 110) / 81 / 2^c

lemma F_step (d : ℕ) :
    ((d+2 : ℕ) : ℚ) * ((d+2 : ℕ) - 1) * ((((d+2 : ℕ) : ℚ)+3)/6) / 2^d + F (d+2+2) = F (d+2) := by
  unfold F
  push_cast
  rw [pow_add, pow_add]
  field_simp
  ring

lemma F_nonneg (c : ℕ) : 0 ≤ F c := by unfold F; positivity

/-- weight of cycle length c -/
def W (c : ℕ) : ℚ := (c : ℚ) * (c - 1) * (((c : ℚ) + 3)/6) / 2^(c-2)

lemma W_tele (J : ℕ) : ∑ j ∈ range J, W (2*j+3) + F (2*J+3) = F 3 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ]
    have h := F_step (2*J+1)
    have e1 : 2*J+1+2 = 2*J+3 := by ring
    have e2 : 2*J+1+2+2 = 2*(J+1)+3 := by ring
    rw [e1, e2] at h
    have hW : W (2*J+3) = ((2*J+3 : ℕ) : ℚ) * ((2*J+3 : ℕ) - 1) * ((((2*J+3 : ℕ) : ℚ)+3)/6) / 2^(2*J+1) := by
      unfold W; rw [show 2*J+3-2 = 2*J+1 by omega]
    linarith

lemma W_nonneg (c : ℕ) (hc : 1 ≤ c) : 0 ≤ W c := by
  unfold W
  have : (1:ℚ) ≤ c := by exact_mod_cast hc
  have : (0:ℚ) ≤ (c:ℚ) - 1 := by linarith
  positivity

lemma W_sum (S : Finset ℕ) (hS : ∀ c ∈ S, Odd c ∧ 3 ≤ c) : ∑ c ∈ S, W c ≤ 848/81 := by
  obtain ⟨L, hL⟩ : ∃ L, ∀ c ∈ S, c < 2*L+3 := by
    refine ⟨S.sup id + 1, fun c hc => ?_⟩
    have := Finset.le_sup (f := id) hc; simp at this; omega
  have hsub : S ⊆ (range L).image (fun j => 2*j+3) := by
    intro c hc
    obtain ⟨⟨x, hx⟩, h3⟩ := hS c hc
    have := hL c hc
    simp only [mem_image, mem_range]
    exact ⟨x-1, by omega, by omega⟩
  have hinj : Set.InjOn (fun j => 2*j+3) (range L : Set ℕ) := by
    intro a _ b _ h; simp at h; omega
  calc ∑ c ∈ S, W c ≤ ∑ c ∈ (range L).image (fun j => 2*j+3), W c := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro c hc _; simp only [mem_image] at hc; obtain ⟨j, _, rfl⟩ := hc; exact W_nonneg _ (by omega)
    _ = ∑ j ∈ range L, W (2*j+3) := Finset.sum_image (fun a ha b hb h => hinj ha hb h)
    _ ≤ F 3 := by have := W_tele L; have := F_nonneg (2*L+3); linarith
    _ = 848/81 := by unfold F; norm_num

/-! ### The inequality -/

def Qt (c r k i : ℕ) : ℤ := if i ≤ k then Q c r (k - i) else 0

def Ec (c r k : ℕ) : ℤ := ∑ i ∈ Icc 1 (c-1), (-1 : ℤ)^(i+1) * (Nat.choose (c-1) i : ℤ) * Qt c r k i

def Cset (n : ℕ) : Finset ℕ := (range n).filter (fun c => Odd c ∧ 3 ≤ c ∧ 2*c+1 ≤ n)

/-- coefficient of x^k in the right side of identity (1) -/
def Dc (n k : ℕ) : ℤ := 2 * (A (n-2) k - A (n-3) k) - 2 * ∑ c ∈ Cset n, Ec c (n-2*c-1) k

/-- single-cycle (r = 0) hypothesis -/
def Base : Prop := ∀ c, Odd c → 3 ≤ c → ∀ j,
  0 ≤ Q c 0 j ∧ Q c 0 j ≤ c * A c j ∧ ((j < 2 ∨ c - 1 < j) → Q c 0 j = 0)

/-- the single-cycle hypothesis, only for the cycle lengths used at size n -/
def BaseN (n : ℕ) : Prop := ∀ c, Odd c → 3 ≤ c → 2*c+1 ≤ n → ∀ j,
  0 ≤ Q c 0 j ∧ Q c 0 j ≤ c * A c j ∧ ((j < 2 ∨ c - 1 < j) → Q c 0 j = 0)

lemma Base_BaseN (hB : Base) (n : ℕ) : BaseN n := fun c hc h3 _ => hB c hc h3

lemma Qt_nonneg (n : ℕ) (hB : BaseN n) (c r k i : ℕ) (hc : Odd c) (h3 : 3 ≤ c) (hn : 2*c+1 ≤ n) :
    0 ≤ Qt c r k i := by
  unfold Qt; split_ifs
  · exact (Q_props c h3 (hB c hc h3 hn) r (k-i)).1
  · exact le_refl _

lemma Ec_le (n : ℕ) (hB : BaseN n) (c r k : ℕ) (hc : Odd c) (h3 : 3 ≤ c) (hn : 2*c+1 ≤ n) :
    Ec c r k ≤ ∑ i ∈ (Icc 1 (c-2)).filter Odd, (Nat.choose (c-1) i : ℤ) * Qt c r k i := by
  unfold Ec
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 (c-1)) Odd]
  have hodd : (Icc 1 (c-1)).filter Odd = (Icc 1 (c-2)).filter Odd := by
    ext i; simp only [mem_filter, mem_Icc]
    obtain ⟨y, hy⟩ := hc
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨x, hx⟩⟩; exact ⟨⟨h1, by omega⟩, ⟨x, hx⟩⟩
    · rintro ⟨⟨h1, h2⟩, hi⟩; exact ⟨⟨h1, by omega⟩, hi⟩
  have hneg : ∑ i ∈ (Icc 1 (c-1)).filter (fun i => ¬ Odd i),
      (-1 : ℤ)^(i+1) * (Nat.choose (c-1) i : ℤ) * Qt c r k i ≤ 0 := by
    apply Finset.sum_nonpos; intro i hi
    simp only [mem_filter] at hi
    have he : Even i := Nat.not_odd_iff_even.mp hi.2
    rw [pow_succ, he.neg_one_pow]
    have := Qt_nonneg n hB c r k i hc h3 hn
    have : (0:ℤ) ≤ Nat.choose (c-1) i := by positivity
    nlinarith
  rw [hodd]
  have hpos : ∑ i ∈ (Icc 1 (c-2)).filter Odd, (-1 : ℤ)^(i+1) * (Nat.choose (c-1) i : ℤ) * Qt c r k i
      = ∑ i ∈ (Icc 1 (c-2)).filter Odd, (Nat.choose (c-1) i : ℤ) * Qt c r k i := by
    apply Finset.sum_congr rfl; intro i hi
    simp only [mem_filter] at hi
    rw [pow_succ, hi.2.neg_one_pow]; ring
  linarith

/-- support facts for a nonzero term -/
lemma Qt_support (n : ℕ) (hB : BaseN n) (c k i : ℕ) (hc : Odd c) (h3 : 3 ≤ c) (hn : 2*c+1 ≤ n)
    (h : Qt c (n-2*c-1) k i ≠ 0) :
    i ≤ k ∧ 2 ≤ k - i ∧ k - i + 1 ≤ n - c - 1 ∧
      Qt c (n-2*c-1) k i ≤ c * A (n-c-1) (k-i) := by
  unfold Qt at h ⊢
  split_ifs at h ⊢ with hik
  · obtain ⟨_, h2, h3'⟩ := Q_props c h3 (hB c hc h3 hn) (n-2*c-1) (k-i)
    have e : c + (n-2*c-1) = n-c-1 := by omega
    rw [e] at h2 h3'
    refine ⟨hik, ?_, ?_, h2⟩
    · by_contra hh; exact h (h3' (Or.inl (by omega)))
    · by_contra hh; exact h (h3' (Or.inr (by omega)))
  · exact absurd rfl h

lemma term_low (n : ℕ) (hB : BaseN n) (c k i : ℕ) (hc : Odd c) (h3 : 3 ≤ c) (hn : 2*c+1 ≤ n)
    (hi1 : 1 ≤ i) (hi2 : i ≤ c-2) :
    ((Nat.choose (c-1) i : ℤ) * Qt c (n-2*c-1) k i : ℚ) ≤
      (c:ℚ) * (c-1) / (i * 2^(c-2)) * A (n-3) (k-1) := by
  by_cases h : Qt c (n-2*c-1) k i = 0
  · rw [h]; simp
    have := A_nonneg (n-3) (k-1)
    have : (1:ℚ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    have : (0:ℚ) ≤ (c:ℚ) - 1 := by linarith
    positivity
  · obtain ⟨hik, hj2, hjN, hQ⟩ := Qt_support n hB c k i hc h3 hn h
    have hp := path (n-c-1) (k-i) hj2 hjN (c-2) (i-1)
    rw [show n-c-1+(c-2) = n-3 by omega, show k-i+(i-1) = k-1 by omega] at hp
    -- i * C(c-1,i) = (c-1) * C(c-2,i-1)
    have hid : (i : ℤ) * Nat.choose (c-1) i = ((c-1 : ℕ) : ℤ) * Nat.choose (c-2) (i-1) := by
      have := Nat.add_one_mul_choose_eq (c-2) (i-1)
      rw [show c-2+1 = c-1 by omega, show i-1+1 = i by omega] at this
      exact_mod_cast (by linarith [this] : i * Nat.choose (c-1) i = (c-1) * Nat.choose (c-2) (i-1))
    have hA := A_nonneg (n-c-1) (k-i)
    have hC : (0:ℤ) ≤ Nat.choose (c-1) i := by positivity
    have key : (i:ℤ) * 2^(c-2) * ((Nat.choose (c-1) i : ℤ) * Qt c (n-2*c-1) k i) ≤
        (c:ℤ) * ((c-1 : ℕ) : ℤ) * A (n-3) (k-1) := by
      calc (i:ℤ) * 2^(c-2) * ((Nat.choose (c-1) i : ℤ) * Qt c (n-2*c-1) k i)
          ≤ (i:ℤ) * 2^(c-2) * ((Nat.choose (c-1) i : ℤ) * (c * A (n-c-1) (k-i))) := by
            gcongr
        _ = (c:ℤ) * ((c-1 : ℕ) : ℤ) * ((Nat.choose (c-2) (i-1) : ℤ) * 2^(c-2) * A (n-c-1) (k-i)) := by
            linear_combination (2^(c-2) * (c:ℤ) * A (n-c-1) (k-i)) * hid
        _ ≤ (c:ℤ) * ((c-1 : ℕ) : ℤ) * A (n-3) (k-1) := by gcongr
    have hipos : (0:ℚ) < (i:ℚ) * 2^(c-2) := by
      have : (0:ℚ) < i := by exact_mod_cast hi1
      positivity
    rw [show ((c-1 : ℕ) : ℤ) = (c:ℤ) - 1 by omega] at key
    rw [div_mul_eq_mul_div, le_div_iff₀ hipos]
    have := (Int.cast_le (R := ℚ)).mpr key
    push_cast at this ⊢
    linarith

lemma term_high (n : ℕ) (hB : BaseN n) (c k i : ℕ) (hc : Odd c) (h3 : 3 ≤ c) (hn : 2*c+1 ≤ n)
    (hi1 : 1 ≤ i) (hi2 : i ≤ c-2) :
    ((Nat.choose (c-1) i : ℤ) * Qt c (n-2*c-1) k i : ℚ) ≤
      (c:ℚ) * (c-1) / ((c-1-i : ℕ) * 2^(c-2)) * A (n-3) k := by
  by_cases h : Qt c (n-2*c-1) k i = 0
  · rw [h]; simp
    have := A_nonneg (n-3) k
    have : (1:ℚ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    have : (0:ℚ) ≤ (c:ℚ) - 1 := by linarith
    positivity
  · obtain ⟨hik, hj2, hjN, hQ⟩ := Qt_support n hB c k i hc h3 hn h
    have hp := path (n-c-1) (k-i) hj2 hjN (c-2) i
    rw [show n-c-1+(c-2) = n-3 by omega, show k-i+i = k by omega] at hp
    have hid : ((c-1-i : ℕ) : ℤ) * Nat.choose (c-1) i = ((c-1 : ℕ) : ℤ) * Nat.choose (c-2) i := by
      have := Nat.choose_mul_succ_eq (c-2) i
      rw [show c-2+1 = c-1 by omega] at this
      exact_mod_cast (by linarith [this] : (c-1-i) * Nat.choose (c-1) i = (c-1) * Nat.choose (c-2) i)
    have hA := A_nonneg (n-c-1) (k-i)
    have hC : (0:ℤ) ≤ Nat.choose (c-1) i := by positivity
    have key : ((c-1-i : ℕ) : ℤ) * 2^(c-2) * ((Nat.choose (c-1) i : ℤ) * Qt c (n-2*c-1) k i) ≤
        (c:ℤ) * ((c-1 : ℕ) : ℤ) * A (n-3) k := by
      calc ((c-1-i : ℕ) : ℤ) * 2^(c-2) * ((Nat.choose (c-1) i : ℤ) * Qt c (n-2*c-1) k i)
          ≤ ((c-1-i : ℕ) : ℤ) * 2^(c-2) * ((Nat.choose (c-1) i : ℤ) * (c * A (n-c-1) (k-i))) := by
            gcongr
        _ = (c:ℤ) * ((c-1 : ℕ) : ℤ) * ((Nat.choose (c-2) i : ℤ) * 2^(c-2) * A (n-c-1) (k-i)) := by
            linear_combination (2^(c-2) * (c:ℤ) * A (n-c-1) (k-i)) * hid
        _ ≤ (c:ℤ) * ((c-1 : ℕ) : ℤ) * A (n-3) k := by gcongr
    have hipos : (0:ℚ) < ((c-1-i : ℕ) : ℚ) * 2^(c-2) := by
      have : (0:ℚ) < ((c-1-i : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < c-1-i)
      positivity
    rw [show ((c-1 : ℕ) : ℤ) = (c:ℤ) - 1 by omega] at key
    rw [div_mul_eq_mul_div, le_div_iff₀ hipos]
    have := (Int.cast_le (R := ℚ)).mpr key
    push_cast at this ⊢
    linarith


lemma harm_refl (c : ℕ) (hc : Odd c) :
    ∑ i ∈ (Icc 1 (c-2)).filter Odd, (1 : ℚ) / ((c-1-i : ℕ) : ℚ) =
      ∑ i ∈ (Icc 1 (c-2)).filter Odd, (1 : ℚ) / i := by
  obtain ⟨y, hy⟩ := hc
  apply Finset.sum_nbij' (fun i => c-1-i) (fun i => c-1-i)
  · intro i hi; simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_Icc] at hi ⊢
    obtain ⟨⟨h1, h2⟩, ⟨x, hx⟩⟩ := hi; exact ⟨⟨by omega, by omega⟩, ⟨y-x-1, by omega⟩⟩
  · intro i hi; simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_Icc] at hi ⊢
    obtain ⟨⟨h1, h2⟩, ⟨x, hx⟩⟩ := hi; exact ⟨⟨by omega, by omega⟩, ⟨y-x-1, by omega⟩⟩
  · intro i hi; simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_Icc] at hi; omega
  · intro i hi; simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_Icc] at hi; omega
  · intro i hi; rfl

lemma M_eq (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k) :
    A (n-2) k - A (n-3) k = ((k:ℤ) - 1) * A (n-3) k + ((n:ℤ) - 1 - k) * A (n-3) (k-1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
  rw [show n-2 = (n-3)+1 by omega, A_succ]
  simp only [Nat.add_sub_cancel]
  push_cast [show 3 ≤ n by omega]
  ring

/-- Main theorem: for n ≥ 23 every coefficient of the right side of (1) is ≥ 0,
assuming the single-cycle statement `Base`. -/
theorem main (n : ℕ) (hB : BaseN n) (hn : 4 ≤ n) (k : ℕ) (hcov : k + 12 ≤ n ∨ 12 ≤ k) : 0 ≤ Dc n k := by
  unfold Dc
  set T := ∑ c ∈ Cset n, ∑ i ∈ (Icc 1 (c-2)).filter Odd,
      (Nat.choose (c-1) i : ℤ) * Qt c (n-2*c-1) k i with hT
  have hST : ∑ c ∈ Cset n, Ec c (n-2*c-1) k ≤ T := by
    apply Finset.sum_le_sum; intro c hc
    simp only [Cset, mem_filter, mem_range] at hc
    exact Ec_le n hB c _ k hc.2.1 hc.2.2.1 hc.2.2.2
  have hcs : ∀ c ∈ Cset n, Odd c ∧ 3 ≤ c ∧ 2*c+1 ≤ n := by
    intro c hc; simp only [Cset, mem_filter, mem_range] at hc; exact hc.2
  suffices hTM : T ≤ A (n-2) k - A (n-3) k by linarith
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · -- k = 0: every term vanishes
    subst hk0
    have : T = 0 := by
      apply Finset.sum_eq_zero; intro c hc; apply Finset.sum_eq_zero; intro i hi
      simp only [mem_filter, mem_Icc] at hi
      simp [Qt, show ¬ i ≤ 0 by omega]
    rw [this, show n-2 = (n-3)+1 by omega, A_zero_left, show n-3 = (n-4)+1 by omega, A_zero_left]; simp
  have hM := M_eq n k (by omega) hk1
  have hA0 := A_nonneg (n-3) k
  have hA1 := A_nonneg (n-3) (k-1)
  -- the two weighted sums
  have hWS := W_sum (Cset n) (fun c hc => ⟨(hcs c hc).1, (hcs c hc).2.1⟩)
  rcases hcov with hlow | hhigh
  · -- small k
    have hT' : (T : ℚ) ≤ (848/81) * A (n-3) (k-1) := by
      calc (T : ℚ) = ∑ c ∈ Cset n, ∑ i ∈ (Icc 1 (c-2)).filter Odd,
            (((Nat.choose (c-1) i : ℤ) * Qt c (n-2*c-1) k i : ℤ) : ℚ) := by rw [hT]; push_cast; rfl
        _ ≤ ∑ c ∈ Cset n, ∑ i ∈ (Icc 1 (c-2)).filter Odd,
            (c:ℚ) * (c-1) / (i * 2^(c-2)) * A (n-3) (k-1) := by
            apply Finset.sum_le_sum; intro c hc; apply Finset.sum_le_sum; intro i hi
            simp only [mem_filter, mem_Icc] at hi
            obtain ⟨h1, h2, h3⟩ := hcs c hc
            have := term_low n hB c k i h1 h2 h3 hi.1.1 hi.1.2
            push_cast at this ⊢; exact this
        _ = ∑ c ∈ Cset n, ((c:ℚ) * (c-1) / 2^(c-2) *
              ∑ i ∈ (Icc 1 (c-2)).filter Odd, (1:ℚ) / i) * A (n-3) (k-1) := by
            apply Finset.sum_congr rfl; intro c hc
            rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i hi
            field_simp
        _ ≤ ∑ c ∈ Cset n, W c * A (n-3) (k-1) := by
            apply Finset.sum_le_sum; intro c hc
            have h3 := (hcs c hc).2.1
            have hh := harm_odd c
            have : (1:ℚ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
            have hA1' : (0:ℚ) ≤ A (n-3) (k-1) := by exact_mod_cast hA1
            unfold W
            have : (0:ℚ) ≤ (c:ℚ) * (c-1) / 2^(c-2) := by
              have : (0:ℚ) ≤ (c:ℚ) - 1 := by linarith
              positivity
            calc (c:ℚ) * (c-1) / 2^(c-2) * (∑ i ∈ (Icc 1 (c-2)).filter Odd, (1:ℚ) / i) * A (n-3) (k-1)
                ≤ (c:ℚ) * (c-1) / 2^(c-2) * (((c:ℚ)+3)/6) * A (n-3) (k-1) := by gcongr
              _ = _ := by ring
        _ = (∑ c ∈ Cset n, W c) * A (n-3) (k-1) := by rw [Finset.sum_mul]
        _ ≤ (848/81) * A (n-3) (k-1) := by
            have : (0:ℚ) ≤ A (n-3) (k-1) := by exact_mod_cast hA1
            gcongr
    have hf : (848/81 : ℚ) ≤ (n:ℚ) - 1 - k := by
      have : (k:ℚ) + 12 ≤ n := by exact_mod_cast (by omega : k + 12 ≤ n)
      linarith
    have hfin : (T : ℚ) ≤ (((k:ℤ) - 1) * A (n-3) k + ((n:ℤ) - 1 - k) * A (n-3) (k-1) : ℤ) := by
      have h0 : (0:ℚ) ≤ ((k:ℚ) - 1) * A (n-3) k := by
        have : (1:ℚ) ≤ k := by exact_mod_cast hk1
        have : (0:ℚ) ≤ A (n-3) k := by exact_mod_cast hA0
        have : (0:ℚ) ≤ (k:ℚ) - 1 := by linarith
        positivity
      have h1' : (0:ℚ) ≤ A (n-3) (k-1) := by exact_mod_cast hA1
      push_cast
      nlinarith
    rw [hM]; exact_mod_cast hfin
  · -- large k
    have hT' : (T : ℚ) ≤ (848/81) * A (n-3) k := by
      calc (T : ℚ) = ∑ c ∈ Cset n, ∑ i ∈ (Icc 1 (c-2)).filter Odd,
            (((Nat.choose (c-1) i : ℤ) * Qt c (n-2*c-1) k i : ℤ) : ℚ) := by rw [hT]; push_cast; rfl
        _ ≤ ∑ c ∈ Cset n, ∑ i ∈ (Icc 1 (c-2)).filter Odd,
            (c:ℚ) * (c-1) / ((c-1-i : ℕ) * 2^(c-2)) * A (n-3) k := by
            apply Finset.sum_le_sum; intro c hc; apply Finset.sum_le_sum; intro i hi
            simp only [mem_filter, mem_Icc] at hi
            obtain ⟨h1, h2, h3⟩ := hcs c hc
            have := term_high n hB c k i h1 h2 h3 hi.1.1 hi.1.2
            push_cast at this ⊢; exact this
        _ = ∑ c ∈ Cset n, ((c:ℚ) * (c-1) / 2^(c-2) *
              ∑ i ∈ (Icc 1 (c-2)).filter Odd, (1:ℚ) / ((c-1-i : ℕ) : ℚ)) * A (n-3) k := by
            apply Finset.sum_congr rfl; intro c hc
            rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i hi
            simp only [mem_filter, mem_Icc] at hi
            have : (0:ℚ) < ((c-1-i : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < c-1-i)
            field_simp
        _ ≤ ∑ c ∈ Cset n, W c * A (n-3) k := by
            apply Finset.sum_le_sum; intro c hc
            have h3 := (hcs c hc).2.1
            have hh := harm_odd c
            rw [← harm_refl c (hcs c hc).1] at hh
            have : (1:ℚ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
            have hA0' : (0:ℚ) ≤ A (n-3) k := by exact_mod_cast hA0
            unfold W
            have : (0:ℚ) ≤ (c:ℚ) * (c-1) / 2^(c-2) := by
              have : (0:ℚ) ≤ (c:ℚ) - 1 := by linarith
              positivity
            calc (c:ℚ) * (c-1) / 2^(c-2) * (∑ i ∈ (Icc 1 (c-2)).filter Odd, (1:ℚ) / ((c-1-i : ℕ) : ℚ)) * A (n-3) k
                ≤ (c:ℚ) * (c-1) / 2^(c-2) * (((c:ℚ)+3)/6) * A (n-3) k := by gcongr
              _ = _ := by ring
        _ = (∑ c ∈ Cset n, W c) * A (n-3) k := by rw [Finset.sum_mul]
        _ ≤ (848/81) * A (n-3) k := by
            have : (0:ℚ) ≤ A (n-3) k := by exact_mod_cast hA0
            gcongr
    have hf : (848/81 : ℚ) ≤ (k:ℚ) - 1 := by
      have : (12:ℚ) ≤ k := by exact_mod_cast (by omega : 12 ≤ k)
      linarith
    have hfin : (T : ℚ) ≤ (((k:ℤ) - 1) * A (n-3) k + ((n:ℤ) - 1 - k) * A (n-3) (k-1) : ℤ) := by
      have h0 : (0:ℚ) ≤ A (n-3) k := by exact_mod_cast hA0
      rcases Nat.lt_or_ge (n-1) k with hbig | hsm
      · have : A (n-3) (k-1) = 0 := A_eq_zero_of_lt _ _ (by omega)
        rw [this]; push_cast; nlinarith
      · have h1' : (0:ℚ) ≤ A (n-3) (k-1) := by exact_mod_cast hA1
        have : (0:ℚ) ≤ (n:ℚ) - 1 - k := by
          have : (k:ℚ) + 1 ≤ n := by exact_mod_cast (by omega : k + 1 ≤ n)
          linarith
        push_cast
        nlinarith
    rw [hM]; exact_mod_cast hfin


set_option maxRecDepth 100000 in
/-- exact check of the small cases (no hypothesis needed) -/
theorem small : ∀ n < 23, 4 ≤ n → ∀ k < 12, 0 ≤ Dc n k := by decide +kernel

/-- Every coefficient of the right side of identity (1) is ≥ 0, for every n ≥ 4,
assuming the single-cycle statement `Base`. -/
theorem all_coeffs_nonneg (n : ℕ) (hB : BaseN n) (hn : 4 ≤ n) (k : ℕ) : 0 ≤ Dc n k := by
  rcases Nat.lt_or_ge k 12 with hk | hk
  · rcases Nat.lt_or_ge n 23 with hn' | hn'
    · exact small n hn' hn k hk
    · exact main n hB hn k (Or.inl (by omega))
  · exact main n hB hn k (Or.inr hk)



/-! ### Power series bookkeeping -/

lemma coeff_one_sub_pow (n i : ℕ) :
    PowerSeries.coeff i ((1 - PowerSeries.X : PowerSeries ℤ)^n) = (-1 : ℤ)^i * Nat.choose n i := by
  induction n generalizing i with
  | zero => cases i <;> simp [PowerSeries.coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_sub, mul_one]
    cases i with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ i =>
      rw [map_sub, mul_comm, PowerSeries.coeff_succ_X_mul, ih, ih, Nat.choose_succ_succ']
      push_cast; ring

lemma coeff_T (m : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    PowerSeries.coeff k ((1 - PowerSeries.X : PowerSeries ℤ)^(m+1) * PowerSeries.mk f) = T m f k := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a ((1 - PowerSeries.X : PowerSeries ℤ)^(m+1)) * PowerSeries.coeff b (PowerSeries.mk f))]
  unfold T
  apply Finset.sum_congr rfl; intro i _
  rw [coeff_one_sub_pow, PowerSeries.coeff_mk]

/-- Worpitzky: T m (j^m) = A m. -/
theorem T_pow (m k : ℕ) : T m (fun j => (j : ℤ)^m) k = A m k := by
  induction m generalizing k with
  | zero =>
    unfold T A
    cases k with
    | zero => simp
    | succ k =>
      simp only [pow_zero, mul_one, if_neg (Nat.succ_ne_zero k)]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hz : ∑ x ∈ range k, (-1 : ℤ) ^ (x + 1 + 1) * ↑(Nat.choose 1 (x + 1 + 1)) = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [Nat.choose_eq_zero_of_lt (by omega : 1 < i + 1 + 1)]; simp)
      simp [hz]
  | succ m ih =>
    cases k with
    | zero =>
      unfold T; simp [A]
    | succ k =>
      have h : (fun j : ℕ => (j : ℤ)^(m+1)) = (fun j : ℕ => (j : ℤ) * (j : ℤ)^m) := by funext j; ring
      rw [h, T_rec, ih, ih, A_succ]


lemma mk_partial (f : ℕ → ℤ) :
    PowerSeries.mk (fun j => ∑ l ∈ range j, f l) =
      PowerSeries.X * (PowerSeries.mk (fun _ => (1:ℤ)) * PowerSeries.mk f) := by
  ext j
  cases j with
  | zero => simp
  | succ j =>
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (PowerSeries.mk (fun _ => (1:ℤ))) * PowerSeries.coeff b (PowerSeries.mk f))]
    simp only [PowerSeries.coeff_mk, one_mul]
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl; intro i hi
    rw [mem_range] at hi; congr 1 <;> omega

lemma coeff_one_sub_mul (φ : PowerSeries ℤ) (k : ℕ) :
    PowerSeries.coeff (k+1) ((1 - PowerSeries.X) * φ) = PowerSeries.coeff (k+1) φ - PowerSeries.coeff k φ := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]

lemma one_sub_mul_mk_one : (1 - PowerSeries.X : PowerSeries ℤ) * PowerSeries.mk (fun _ => (1:ℤ)) = 1 := by
  rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one ℤ

lemma mk_Sc (c : ℕ) (hc : 2 ≤ c) (g : ℕ → ℤ) :
    PowerSeries.mk (fun j => ∑ l ∈ range j, (Nat.choose (c+j-l-2) (j-l) : ℤ) * g l) =
      (PowerSeries.invOneSubPow ℤ (c-1)).val * PowerSeries.mk g - PowerSeries.mk g := by
  rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ (c-1) (by omega)]
  ext j
  rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (PowerSeries.mk (fun n => ((Nat.choose (c-1-1+n) (c-1-1) : ℕ) : ℤ))) *
        PowerSeries.coeff b (PowerSeries.mk g))]
  simp only [PowerSeries.coeff_mk]
  rw [Finset.sum_range_succ', Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
    add_sub_cancel_right, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl; intro i hi
  rw [mem_range] at hi
  rw [show j - (j - 1 - i) = i + 1 by omega, show c + j - (j - 1 - i) - 2 = (c-1-1) + (i+1) by omega,
    show j - (i+1) = j - 1 - i by omega, Nat.choose_symm_add]

/-! ### The paper's formulas (Elizalde–Moore, Lemma 6.7, Theorems 6.8, 6.9) -/

/-- a(n,k), equation (11) -/
def aP (n k : ℕ) : ℤ := ∑ i ∈ Icc 1 (n-1), (k : ℤ)^(n-i-1) * psi k i
/-- I_n(Σ_k) = a(n,k) + (k-2)k^(n-2) -/
def Ipos (n k : ℕ) : ℤ := aP n k + ((k:ℤ) - 2) * (k:ℤ)^(n-2)
/-- p(n,k), Lemma 6.7 -/
def pneg (n k : ℕ) : ℤ := aP n k + ((k:ℤ)^2 - 2) * (k:ℤ)^(n-3) - 2 * ∑ j ∈ Icc 1 (k-1), (j:ℤ)^(n-3)
  - 2 * ∑ c ∈ (Icc 1 ((n-1)/2)).filter Odd, ∑ j ∈ Icc 1 (k-1),
      (Nat.choose (c+k-j-2) (k-j) : ℤ) * (j:ℤ)^(n-2*c-1) * psi j c
/-- b(n,k), Theorem 6.8 -/
def bneg (n k : ℕ) : ℤ := ∑ j ∈ Icc 2 k, (-1 : ℤ)^(k-j) * (Nat.choose n (k-j) : ℤ) * pneg n j
/-- b'(n,k), Theorem 6.9 -/
def bpos (n k : ℕ) : ℤ := ∑ j ∈ Icc 2 k, (-1 : ℤ)^(k-j) * (Nat.choose n (k-j) : ℤ) * Ipos n j

/-- The simplified difference p - I (valid for every j when n ≥ 4). -/
def Pf (n j : ℕ) : ℤ := 2 * (j:ℤ)^(n-2) - 2 * (j:ℤ)^(n-3) - 2 * ∑ l ∈ range j, (l:ℤ)^(n-3)
  - 2 * ∑ c ∈ Cset n, ∑ l ∈ range j, (Nat.choose (c+j-l-2) (j-l) : ℤ) * (psi l c * (l:ℤ)^(n-2*c-1))


lemma EcT (c r k : ℕ) (hc : 2 ≤ c) : Q c r k - T (c-2) (Q c r) k = Ec c r k := by
  set F : ℕ → ℤ := fun i => (-1 : ℤ)^i * (Nat.choose (c-1) i : ℤ) * (if i ≤ k then Q c r (k-i) else 0) with hF
  have hT : T (c-2) (Q c r) k = ∑ i ∈ range (k+c+1), F i := by
    unfold T
    rw [show c - 2 + 1 = c - 1 by omega]
    apply Finset.sum_subset_zero_on_sdiff (Finset.range_subset_range.mpr (by omega : k+1 ≤ k+c+1))
    · intro i hi; simp only [mem_sdiff, mem_range] at hi; simp [hF, show ¬ i ≤ k by omega]
    · intro i hi; simp only [mem_range] at hi; simp [hF, show i ≤ k by omega]
  have hE : Ec c r k = -(∑ i ∈ Icc 1 (k+c), F i) := by
    unfold Ec
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_subset_zero_on_sdiff (Finset.Icc_subset_Icc_right (by omega : c - 1 ≤ k + c))
    · intro i hi; simp only [mem_sdiff, mem_Icc] at hi
      simp [hF, Nat.choose_eq_zero_of_lt (by omega : c - 1 < i)]
    · intro i hi; simp only [hF, Qt]; ring
  have hsplit : ∑ i ∈ range (k+c+1), F i = F 0 + ∑ i ∈ Icc 1 (k+c), F i := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ',
      show k + c + 1 - 1 = k + c by omega, add_comm]
    congr 1; apply Finset.sum_congr rfl; intro i _; rw [add_comm]
  rw [hT, hE, hsplit]
  simp [hF]

lemma coeff_Sc (n c k : ℕ) (hc : 3 ≤ c) (hn : 2*c+1 ≤ n) :
    PowerSeries.coeff k ((1 - PowerSeries.X : PowerSeries ℤ)^(n-1) *
      PowerSeries.mk (fun j => ∑ l ∈ range j, (Nat.choose (c+j-l-2) (j-l) : ℤ) * (psi l c * (l:ℤ)^(n-2*c-1))))
      = Ec c (n-2*c-1) k := by
  rw [mk_Sc c (by omega)]
  set G := PowerSeries.mk (fun l => psi l c * (l:ℤ)^(n-2*c-1)) with hG
  have hQ : (1 - PowerSeries.X : PowerSeries ℤ)^(n-c) * G = PowerSeries.mk (Q c (n-2*c-1)) := by
    ext j; rw [PowerSeries.coeff_mk, show n - c = (c + (n-2*c-1)) + 1 by omega, coeff_T]; rfl
  have hinv := PowerSeries.one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow ℤ (n-c) (c-1)
  rw [show n - c + (c-1) = n - 1 by omega] at hinv
  have hexp : (1 - PowerSeries.X : PowerSeries ℤ)^(n-1) * ((PowerSeries.invOneSubPow ℤ (c-1)).val * G - G)
      = (1 - PowerSeries.X)^(n-c) * G - (1 - PowerSeries.X)^(c-2+1) * ((1 - PowerSeries.X)^(n-c) * G) := by
    rw [mul_sub, ← mul_assoc, hinv, ← mul_assoc, ← pow_add, show c - 2 + 1 + (n - c) = n - 1 by omega]
  rw [hexp, hQ, map_sub, coeff_T, PowerSeries.coeff_mk]
  exact EcT c (n-2*c-1) k (by omega)


lemma psi_zero (c : ℕ) (hc : 1 ≤ c) : psi 0 c = 0 := by
  unfold psi
  apply Finset.sum_eq_zero; intro d hd
  have hd' : 0 < c / d := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
  simp [zero_pow (Nat.pos_iff_ne_zero.mp hd')]

lemma T_sub (m : ℕ) (f g : ℕ → ℤ) (k : ℕ) : T m (fun j => f j - g j) k = T m f k - T m g k := by
  unfold T; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring

lemma T_smul (m : ℕ) (a : ℤ) (f : ℕ → ℤ) (k : ℕ) : T m (fun j => a * f j) k = a * T m f k := by
  unfold T; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring

lemma T_sum (m : ℕ) (S : Finset ℕ) (f : ℕ → ℕ → ℤ) (k : ℕ) :
    T m (fun j => ∑ c ∈ S, f c j) k = ∑ c ∈ S, T m (f c) k := by
  unfold T; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]

lemma T_succ_left (m : ℕ) (f : ℕ → ℤ) (k : ℕ) : T (m+1) f (k+1) = T m f (k+1) - T m f k := by
  rw [← coeff_T, ← coeff_T, ← coeff_T, pow_succ, mul_comm _ (1 - PowerSeries.X), mul_assoc,
    coeff_one_sub_mul]

lemma T_partial_shift (m : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    T (m+1) (fun j => ∑ l ∈ range j, f l) (k+1) = T m f k := by
  rw [← coeff_T, ← coeff_T, mk_partial]
  have : (1 - PowerSeries.X : PowerSeries ℤ)^(m+1+1) *
      (PowerSeries.X * (PowerSeries.mk (fun _ => (1:ℤ)) * PowerSeries.mk f)) =
      PowerSeries.X * ((1 - PowerSeries.X)^(m+1) * PowerSeries.mk f) := by
    rw [pow_succ]
    calc (1 - PowerSeries.X : PowerSeries ℤ)^(m+1) * (1 - PowerSeries.X) *
          (PowerSeries.X * (PowerSeries.mk (fun _ => (1:ℤ)) * PowerSeries.mk f))
        = PowerSeries.X * ((1 - PowerSeries.X)^(m+1) * PowerSeries.mk f) *
            ((1 - PowerSeries.X) * PowerSeries.mk (fun _ => (1:ℤ))) := by ring
      _ = _ := by rw [one_sub_mul_mk_one, mul_one]
  rw [this, PowerSeries.coeff_succ_X_mul]

lemma T_partial (m : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    ∑ j ∈ range (k+1), T (m+1) f j = T m f k := by
  induction k with
  | zero => simp [T]
  | succ k ih => rw [Finset.sum_range_succ, ih, T_succ_left]; ring

lemma Icc_range (f : ℕ → ℤ) (hf : f 0 = 0) (j : ℕ) (hj : 1 ≤ j) :
    ∑ l ∈ Icc 1 (j-1), f l = ∑ l ∈ range j, f l := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
  rw [Nat.add_sub_cancel, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel, Finset.sum_range_succ', hf, add_zero]
  apply Finset.sum_congr rfl; intro i _; rw [add_comm]

lemma Pf_eq (n j : ℕ) (hn : 4 ≤ n) (hj : 2 ≤ j) : pneg n j - Ipos n j = Pf n j := by
  unfold pneg Ipos Pf
  have h1 : ∑ l ∈ Icc 1 (j-1), (l:ℤ)^(n-3) = ∑ l ∈ range j, (l:ℤ)^(n-3) :=
    Icc_range _ (by simp; omega) j (by omega)
  have hset : (Icc 1 ((n-1)/2)).filter Odd = insert 1 (Cset n) := by
    ext c; simp only [mem_filter, mem_Icc, mem_insert, Cset, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨x, hx⟩⟩
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · left; omega
      · right; exact ⟨by omega, ⟨x, hx⟩, by omega, by omega⟩
    · rintro (h | ⟨_, ⟨x, hx⟩, h3, h4⟩)
      · subst h; exact ⟨⟨le_refl _, by omega⟩, ⟨0, rfl⟩⟩
      · exact ⟨⟨by omega, by omega⟩, ⟨x, hx⟩⟩
  have h1n : (1:ℕ) ∉ Cset n := by simp [Cset]
  rw [hset, Finset.sum_insert h1n]
  have hc1 : ∑ l ∈ Icc 1 (j-1), (Nat.choose (1+j-l-2) (j-l) : ℤ) * (l:ℤ)^(n-2*1-1) * psi l 1 = 0 := by
    apply Finset.sum_eq_zero; intro l hl; simp only [mem_Icc] at hl
    rw [Nat.choose_eq_zero_of_lt (by omega : 1+j-l-2 < j-l)]; simp
  have hc : ∀ c ∈ Cset n, ∑ l ∈ Icc 1 (j-1), (Nat.choose (c+j-l-2) (j-l) : ℤ) * (l:ℤ)^(n-2*c-1) * psi l c
      = ∑ l ∈ range j, (Nat.choose (c+j-l-2) (j-l) : ℤ) * (psi l c * (l:ℤ)^(n-2*c-1)) := by
    intro c hc
    simp only [Cset, mem_filter, mem_range] at hc
    rw [Icc_range _ (by rw [psi_zero c (by omega)]; ring) j (by omega)]
    apply Finset.sum_congr rfl; intro l _; ring
  rw [hc1, zero_add, Finset.sum_congr rfl hc, h1]
  have e : (j:ℤ)^(n-2) = (j:ℤ) * (j:ℤ)^(n-3) := by
    rw [show n - 2 = (n-3) + 1 by omega, pow_succ]; ring
  rw [e]; ring

lemma Pf_small (n j : ℕ) (hn : 4 ≤ n) (hj : j ≤ 1) : Pf n j = 0 := by
  unfold Pf
  interval_cases j
  · simp [zero_pow (by omega : n - 2 ≠ 0), zero_pow (by omega : n - 3 ≠ 0)]
  · have : ∀ c ∈ Cset n, ∑ l ∈ range 1, (Nat.choose (c+1-l-2) (1-l) : ℤ) * (psi l c * (l:ℤ)^(n-2*c-1)) = 0 := by
      intro c hc; simp only [Cset, mem_filter, mem_range] at hc
      simp [psi_zero c (by omega)]
    rw [Finset.sum_eq_zero this]
    simp [zero_pow (by omega : n - 3 ≠ 0)]

theorem T_Pf (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k) : T (n-2) (Pf n) k = Dc n k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
  have hPf : Pf n = fun j : ℕ => ((2:ℤ) * (j:ℤ)^(n-2) - 2 * (j:ℤ)^(n-3)) - 2 * ∑ l ∈ range j, (l:ℤ)^(n-3)
      - 2 * ∑ c ∈ Cset n, (fun c j => ∑ l ∈ range j, (Nat.choose (c+j-l-2) (j-l) : ℤ) * (psi l c * (l:ℤ)^(n-2*c-1))) c j := by
    funext j; rfl
  rw [hPf]
  simp only [T_sub, T_smul]
  rw [T_sum]
  have e2 : n - 2 = (n-3) + 1 := by omega
  have a1 : T (n-2) (fun j => (j:ℤ)^(n-2)) (k'+1) = A (n-2) (k'+1) := T_pow _ _
  have a2 : T (n-2) (fun j => (j:ℤ)^(n-3)) (k'+1) = A (n-3) (k'+1) - A (n-3) k' := by
    rw [e2, T_succ_left, T_pow, T_pow]
  have a3 : T (n-2) (fun j => ∑ l ∈ range j, (l:ℤ)^(n-3)) (k'+1) = A (n-3) k' := by
    rw [e2, T_partial_shift, T_pow]
  have a4 : ∀ c ∈ Cset n, T (n-2) (fun j => ∑ l ∈ range j, (Nat.choose (c+j-l-2) (j-l) : ℤ) *
      (psi l c * (l:ℤ)^(n-2*c-1))) (k'+1) = Ec c (n-2*c-1) (k'+1) := by
    intro c hc
    simp only [Cset, mem_filter, mem_range] at hc
    rw [← coeff_T, show n - 2 + 1 = n - 1 by omega]
    exact coeff_Sc n c (k'+1) hc.2.2.1 hc.2.2.2
  rw [a1, a2, a3, Finset.sum_congr rfl a4]
  unfold Dc; ring

/-- **Identity (1)**: from the paper's formulas (Lemma 6.7, Theorems 6.8 and 6.9),
the difference of the pattern counts equals `Dc n k`. -/
theorem identity (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) :
    ∑ j ∈ Icc 2 k, (bneg n j - bpos n j) = Dc n k := by
  have hb : ∀ j, bneg n j - bpos n j = T (n-1) (Pf n) j := by
    intro j
    unfold bneg bpos T
    rw [← Finset.sum_sub_distrib]
    have step1 : ∑ x ∈ Icc 2 j, ((-1 : ℤ)^(j-x) * (Nat.choose n (j-x) : ℤ) * pneg n x
        - (-1 : ℤ)^(j-x) * (Nat.choose n (j-x) : ℤ) * Ipos n x)
        = ∑ x ∈ range (j+1), (-1 : ℤ)^(j-x) * (Nat.choose n (j-x) : ℤ) * Pf n x := by
      apply Finset.sum_subset_zero_on_sdiff
      · intro x hx; simp only [mem_Icc] at hx; simp only [mem_range]; omega
      · intro x hx; simp only [mem_sdiff, mem_range, mem_Icc] at hx
        rw [Pf_small n x hn (by omega)]; ring
      · intro x hx; simp only [mem_Icc] at hx
        rw [← Pf_eq n x hn hx.1]; ring
    rw [step1, ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl; intro i hi; simp only [mem_range] at hi
    rw [show j - (j + 1 - 1 - i) = i by omega, show j + 1 - 1 - i = j - i by omega,
      show n - 1 + 1 = n by omega]
  rw [Finset.sum_congr rfl (fun j _ => hb j)]
  have hsum : ∑ j ∈ Icc 2 k, T (n-1) (Pf n) j = ∑ j ∈ range (k+1), T (n-1) (Pf n) j := by
    apply Finset.sum_subset_zero_on_sdiff
    · intro x hx; simp only [mem_Icc] at hx; simp only [mem_range]; omega
    · intro x hx; simp only [mem_sdiff, mem_range, mem_Icc] at hx
      unfold T
      apply Finset.sum_eq_zero; intro i hi; simp only [mem_range] at hi
      rw [Pf_small n (x-i) hn (by omega)]; ring
    · intro x _; rfl
  rw [hsum, show n - 1 = (n-2) + 1 by omega, T_partial, T_Pf n k hn (by omega)]

/-- **Theorem (right half of Archer's Conjecture 3.11 / Elizalde–Moore Conjecture 7.4)**,
in terms of the paper's counting formulas: for n ≥ 4 and k ≥ 2,
Σ_{j≤k} b'(n,j) ≤ Σ_{j≤k} b(n,j), assuming the single-cycle statement `Base`. -/
theorem right_half (n k : ℕ) (hB : BaseN n) (hn : 4 ≤ n) (hk : 2 ≤ k) :
    ∑ j ∈ Icc 2 k, bpos n j ≤ ∑ j ∈ Icc 2 k, bneg n j := by
  have h := identity n k hn hk
  have h2 := all_coeffs_nonneg n hB hn k
  rw [Finset.sum_sub_distrib] at h
  linarith

lemma sum_mu (c : ℕ) (hc : 2 ≤ c) : ∑ d ∈ c.divisors, (ArithmeticFunction.moebius d : ℤ) = 0 := by
  have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub
    (R := ℤ) (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
    ArithmeticFunction.isMultiplicative_zeta.natCast (n := c) (by omega)
  have hne : c.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p, hp⟩ := hne
  have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [Finset.prod_eq_zero hp (by simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hp0])] at h
  rw [h]
  apply Finset.sum_congr rfl; intro d hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hd0]

lemma A_diag (m : ℕ) : A (m+1) (m+1) = 1 := by
  induction m with
  | zero => simp [A]
  | succ m ih => rw [A_succ, ih, A_eq_zero_of_lt (m+1) (m+1+1) (by omega)]; push_cast; ring

lemma T_shift (m s : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    T (m+s) f k = ∑ i ∈ range (k+1), (-1 : ℤ)^i * (Nat.choose s i : ℤ) * T m f (k-i) := by
  rw [← coeff_T, show m + s + 1 = s + (m+1) by ring, pow_add, mul_assoc, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a ((1 - PowerSeries.X : PowerSeries ℤ)^s) *
        PowerSeries.coeff b ((1 - PowerSeries.X)^(m+1) * PowerSeries.mk f))]
  apply Finset.sum_congr rfl; intro i _
  rw [coeff_one_sub_pow, coeff_T]

lemma T_pow_top (e c k : ℕ) (he : 1 ≤ e) (hec : e ≤ c) (hk : c ≤ k) :
    T c (fun j => (j:ℤ)^e) k = if k = c then (-1 : ℤ)^(c-e) else 0 := by
  rw [show c = e + (c-e) by omega, T_shift]
  simp only [T_pow]
  rw [show e + (c - e) - e = c - e by omega]
  rw [Finset.sum_eq_single (c-e)]
  · split_ifs with h
    · rw [show k - (c-e) = e by omega, Nat.choose_self, show e = (e-1)+1 by omega, A_diag]; simp
    · rw [A_eq_zero_of_lt e (k-(c-e)) (by omega)]; simp
  · intro i _ hi
    rcases Nat.lt_or_ge (c-e) i with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; simp
    · rw [A_eq_zero_of_lt e (k-i) (by omega)]; simp
  · intro h; simp only [mem_range] at h
    rw [A_eq_zero_of_lt e (k-(c-e)) (by omega)]; simp

lemma Q0_eq (c k : ℕ) : Q c 0 k = ∑ d ∈ c.divisors, (ArithmeticFunction.moebius d : ℤ) * T c (fun j => (j:ℤ)^(c/d)) k := by
  unfold Q psi
  rw [Nat.add_zero]
  have : (fun j : ℕ => (∑ d ∈ c.divisors, (ArithmeticFunction.moebius d : ℤ) * (j:ℤ)^(c/d)) * (j:ℤ)^0) =
      (fun j : ℕ => ∑ d ∈ c.divisors, (fun d j => (ArithmeticFunction.moebius d : ℤ) * (j:ℤ)^(c/d)) d j) := by
    funext j; simp
  rw [this, T_sum]
  apply Finset.sum_congr rfl; intro d _
  exact T_smul c _ (fun j => (j:ℤ)^(c/d)) k

lemma Q0_top (c k : ℕ) (hc : Odd c) (h3 : 3 ≤ c) (hk : c ≤ k) : Q c 0 k = 0 := by
  rw [Q0_eq]
  have : ∀ d ∈ c.divisors, (ArithmeticFunction.moebius d : ℤ) * T c (fun j => (j:ℤ)^(c/d)) k
      = if k = c then (ArithmeticFunction.moebius d : ℤ) else 0 := by
    intro d hd
    have hd1 : 1 ≤ c / d := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
    rw [T_pow_top (c/d) c k hd1 (Nat.div_le_self c d) hk]
    split_ifs with h
    · -- c - c/d is even
      have hdvd := Nat.dvd_of_mem_divisors hd
      obtain ⟨q, hq⟩ := hdvd
      have hq' : c / d = q := by
        rw [hq, Nat.mul_div_cancel_left q (Nat.pos_of_mem_divisors hd)]
      have hodd : Odd q := by
        rw [hq] at hc; exact (Nat.odd_mul.mp hc).2
      have hev : Even (c - c/d) := by
        rw [hq']; exact Nat.Odd.sub_odd hc hodd
      rw [hev.neg_one_pow]; ring
    · ring
  rw [Finset.sum_congr rfl this]
  split_ifs with h
  · exact sum_mu c (by omega)
  · simp

lemma Q0_one (c : ℕ) (h2 : 2 ≤ c) : Q c 0 1 = 0 := by
  unfold Q T
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one, Nat.choose_one_right,
    Nat.add_zero, Nat.sub_zero, Nat.sub_self, mul_one]
  rw [psi_zero c (by omega)]
  unfold psi
  simp only [Nat.cast_one, one_pow, mul_one]
  rw [sum_mu c h2]; ring

lemma A_one : ∀ m : ℕ, A (m+1) 1 = 1
  | 0 => by simp [A]
  | m+1 => by rw [A_succ, A_one m, A_zero_left]; push_cast; ring

lemma A_two_ge (m : ℕ) (hm : 2 ≤ m) : 2 ≤ A (m+1) 2 := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m-1, by omega⟩
  rw [show (2:ℕ) = 1 + 1 from rfl, A_succ, A_one p]
  have := A_nonneg (p+1) 2
  push_cast; nlinarith

lemma A_top_ge (m : ℕ) (hm : 2 ≤ m) : 2 ≤ A (m+1) m := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m-1, by omega⟩
  rw [A_succ, A_diag p]
  have := A_nonneg (p+1) p
  push_cast; nlinarith

lemma coef_expr (m s k : ℕ) :
    T (m+s) (fun j => (j:ℤ)^m) k = ∑ i ∈ range (k+1), (-1 : ℤ)^i * (Nat.choose s i : ℤ) * A m (k-i) := by
  rw [T_shift]; simp only [T_pow]

lemma term_bd (m s k i : ℕ) (hm : 2 ≤ m) (hs : 1 ≤ s) (hk2 : 2 ≤ k) (hk : k + 1 ≤ m + s) (hi : i ≤ k) :
    (Nat.choose s i : ℤ) * A m (k-i) * 2^s ≤ s * A (m+s) k := by
  have hA := A_nonneg (m+s) k
  have hC : (0:ℤ) ≤ Nat.choose s i := by positivity
  have hs' : (1:ℤ) ≤ s := by exact_mod_cast hs
  rcases Nat.lt_or_ge m (k-i) with h | h
  · rw [A_eq_zero_of_lt m (k-i) h]; nlinarith
  rcases Nat.eq_zero_or_pos (k-i) with h0 | h0
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m-1, by omega⟩
    rw [h0, A_zero_left]; nlinarith
  by_cases h1 : k - i = 1
  · -- low end
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m-1, by omega⟩
    rw [h1, A_one p, mul_one]
    obtain ⟨q, hq⟩ : ∃ q, i = q + 1 := ⟨i-1, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, s = r + 1 := ⟨s-1, by omega⟩
    have hp := path (p+1+1) 2 (le_refl _) (by omega) r q
    have h2 := A_two_ge (p+1) hm
    have hid : ((r+1 : ℕ) : ℤ) * (Nat.choose r q : ℤ) = (Nat.choose (r+1) (q+1) : ℤ) * ((q+1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq r q
    rw [show p+1+1+r = p+1+s by omega, show 2 + q = k by omega] at hp
    subst hq; subst hr
    have hC0 : (0:ℤ) ≤ Nat.choose r q := by positivity
    have hq1 : (1:ℤ) ≤ ((q+1 : ℕ) : ℤ) := by push_cast; linarith [(Nat.cast_nonneg q : (0:ℤ) ≤ q)]
    have h2r : (0:ℤ) < 2^r := by positivity
    rw [pow_succ]
    have : (Nat.choose (r+1) (q+1) : ℤ) ≤ (Nat.choose (r+1) (q+1) : ℤ) * ((q+1 : ℕ) : ℤ) := by nlinarith
    have hk' : (Nat.choose r q : ℤ) * 2^r * 2 ≤ A (p+1+(r+1)) k := by nlinarith
    calc (Nat.choose (r+1) (q+1) : ℤ) * (2^r * 2) ≤ (Nat.choose (r+1) (q+1) : ℤ) * ((q+1 : ℕ) : ℤ) * (2^r*2) := by nlinarith
      _ = ((r+1 : ℕ) : ℤ) * ((Nat.choose r q : ℤ) * 2^r * 2) := by rw [← hid]; ring
      _ ≤ ((r+1 : ℕ) : ℤ) * A (p+1+(r+1)) k := by
          apply mul_le_mul_of_nonneg_left hk'; positivity
  by_cases hmm : k - i = m
  · -- top end
    rw [hmm]
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m-1, by omega⟩
    rw [A_diag p, mul_one]
    obtain ⟨r, hr⟩ : ∃ r, s = r + 1 := ⟨s-1, by omega⟩
    have hp := path (p+1+1) (p+1) hm (le_refl _) r i
    have h2 := A_top_ge (p+1) hm
    have hid : (Nat.choose r i : ℤ) * ((r+1 : ℕ) : ℤ) = (Nat.choose (r+1) i : ℤ) * ((r+1-i : ℕ) : ℤ) := by
      exact_mod_cast Nat.choose_mul_succ_eq r i
    rw [show p+1+1+r = p+1+s by omega, show p+1+i = k by omega] at hp
    subst hr
    have hC0 : (0:ℤ) ≤ Nat.choose r i := by positivity
    have hq1 : (1:ℤ) ≤ ((r+1-i : ℕ) : ℤ) := by
      have : 1 ≤ r+1-i := by omega
      exact_mod_cast this
    have h2r : (0:ℤ) < 2^r := by positivity
    rw [pow_succ]
    have hk' : (Nat.choose r i : ℤ) * 2^r * 2 ≤ A (p+1+(r+1)) k := by nlinarith
    calc (Nat.choose (r+1) i : ℤ) * (2^r * 2) ≤ (Nat.choose (r+1) i : ℤ) * ((r+1-i : ℕ) : ℤ) * (2^r*2) := by
          apply mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hq1); positivity
      _ = ((r+1 : ℕ) : ℤ) * ((Nat.choose r i : ℤ) * 2^r * 2) := by rw [← hid]; ring
      _ ≤ ((r+1 : ℕ) : ℤ) * A (p+1+(r+1)) k := by
          apply mul_le_mul_of_nonneg_left hk'; positivity
  · -- interior
    have hp := path m (k-i) (by omega) (by omega) s i
    rw [show k - i + i = k by omega] at hp
    have hA' := A_nonneg m (k-i)
    nlinarith

lemma coef_bd (m s k : ℕ) (hm : 2 ≤ m) (hs : 1 ≤ s) (hk2 : 2 ≤ k) (hk : k + 1 ≤ m + s) :
    |T (m+s) (fun j => (j:ℤ)^m) k| * 2^s ≤ (k+1) * s * A (m+s) k := by
  rw [coef_expr]
  calc |∑ i ∈ range (k+1), (-1 : ℤ)^i * (Nat.choose s i : ℤ) * A m (k-i)| * 2^s
      ≤ (∑ i ∈ range (k+1), |(-1 : ℤ)^i * (Nat.choose s i : ℤ) * A m (k-i)|) * 2^s := by
        apply mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _); positivity
    _ = ∑ i ∈ range (k+1), (Nat.choose s i : ℤ) * A m (k-i) * 2^s := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity : (0:ℤ) ≤ Nat.choose s i), abs_of_nonneg (A_nonneg _ _)]
    _ ≤ ∑ i ∈ range (k+1), (s : ℤ) * A (m+s) k := by
        apply Finset.sum_le_sum; intro i hi
        exact term_bd m s k i hm hs hk2 hk (by simp at hi; omega)
    _ = (k+1) * s * A (m+s) k := by simp; ring

lemma coef_bd_one (s k : ℕ) (hs : 2 ≤ s) (hk2 : 2 ≤ k) (hk : k ≤ s) :
    |T (1+s) (fun j => (j:ℤ)^1) k| * 2^s ≤ s * s * A (1+s) k := by
  rw [coef_expr]
  rw [Finset.sum_eq_single (k-1)]
  · rw [show k - (k-1) = 1 by omega, A_one 0, mul_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0:ℤ) ≤ Nat.choose s (k-1))]
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s-2, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, k = q + 2 := ⟨k-2, by omega⟩
    subst hq
    have hp := path 3 2 (le_refl _) (by norm_num) r q
    rw [show 3 + r = 1 + (r+2) by omega, show 2 + q = q + 2 by omega] at hp
    have hA3 : A 3 2 = 4 := by decide
    rw [hA3] at hp
    have e1 : ((r+1+1 : ℕ) : ℤ) * (Nat.choose (r+1) q : ℤ) = (Nat.choose (r+1+1) (q+1) : ℤ) * ((q+1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (r+1) q
    have e2 : (Nat.choose r q : ℤ) * ((r+1 : ℕ) : ℤ) = (Nat.choose (r+1) q : ℤ) * ((r+1-q : ℕ) : ℤ) := by
      exact_mod_cast Nat.choose_mul_succ_eq r q
    have hq1 : (1:ℤ) ≤ ((q+1 : ℕ) : ℤ) := by push_cast; linarith [(Nat.cast_nonneg q : (0:ℤ) ≤ q)]
    have hr1 : (1:ℤ) ≤ ((r+1-q : ℕ) : ℤ) := by
      have : 1 ≤ r+1-q := by omega
      exact_mod_cast this
    rw [show q + 2 - 1 = q + 1 by omega]
    have hC1 : (0:ℤ) ≤ Nat.choose (r+1) q := by positivity
    have hC2 : (0:ℤ) ≤ Nat.choose (r+2) (q+1) := by positivity
    have h2r : (0:ℤ) < 2^r := by positivity
    have hA := A_nonneg (1+(r+2)) (q+2)
    -- C(r+2,q+1) ≤ C(r+2,q+1)(q+1) = (r+2) C(r+1,q) ≤ (r+2) C(r+1,q)(r+1-q) = (r+2)(r+1) C(r,q)
    have s1 : (Nat.choose (r+2) (q+1) : ℤ) ≤ ((r+2 : ℕ) : ℤ) * ((r+1 : ℕ) : ℤ) * (Nat.choose r q : ℤ) := by
      have := e1; have := e2
      have a1 : (Nat.choose (r+2) (q+1) : ℤ) ≤ (Nat.choose (r+2) (q+1) : ℤ) * ((q+1 : ℕ) : ℤ) := by nlinarith
      have a2 : (Nat.choose (r+1) q : ℤ) ≤ (Nat.choose (r+1) q : ℤ) * ((r+1-q : ℕ) : ℤ) := by nlinarith
      have a3 : (0:ℤ) ≤ ((r+2 : ℕ) : ℤ) := by positivity
      calc (Nat.choose (r+2) (q+1) : ℤ) ≤ (Nat.choose (r+2) (q+1) : ℤ) * ((q+1 : ℕ) : ℤ) := a1
        _ = ((r+2 : ℕ) : ℤ) * (Nat.choose (r+1) q : ℤ) := by rw [← e1]
        _ ≤ ((r+2 : ℕ) : ℤ) * ((Nat.choose (r+1) q : ℤ) * ((r+1-q : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left a2 a3
        _ = ((r+2 : ℕ) : ℤ) * ((r+1 : ℕ) : ℤ) * (Nat.choose r q : ℤ) := by rw [← e2]; ring
    have hp' : (Nat.choose r q : ℤ) * 2^(r+2) ≤ A (1+(r+2)) (q+2) := by
      rw [pow_add]; norm_num; nlinarith
    have hrr : ((r+1 : ℕ) : ℤ) ≤ ((r+2 : ℕ) : ℤ) := by push_cast; linarith
    calc (Nat.choose (r+2) (q+1) : ℤ) * 2^(r+2) ≤ ((r+2 : ℕ) : ℤ) * ((r+1 : ℕ) : ℤ) * (Nat.choose r q : ℤ) * 2^(r+2) := by
          apply mul_le_mul_of_nonneg_right s1; positivity
      _ = ((r+2 : ℕ) : ℤ) * ((r+1 : ℕ) : ℤ) * ((Nat.choose r q : ℤ) * 2^(r+2)) := by ring
      _ ≤ ((r+2 : ℕ) : ℤ) * ((r+1 : ℕ) : ℤ) * A (1+(r+2)) (q+2) := by
          apply mul_le_mul_of_nonneg_left hp'; positivity
      _ ≤ ((r+2 : ℕ) : ℤ) * ((r+2 : ℕ) : ℤ) * A (1+(r+2)) (q+2) := by
          apply mul_le_mul_of_nonneg_right _ hA
          apply mul_le_mul_of_nonneg_left hrr; positivity
  · intro i hi hik
    simp at hi
    rcases Nat.eq_zero_or_pos (k-i) with h0 | h0
    · rw [h0, A_zero_left]; simp
    · rw [A_eq_zero_of_lt 1 (k-i) (by omega)]; simp
  · intro h; simp at h


lemma cube_aux : ∀ q : ℕ, 7 ≤ q → (3*q+3)^3 ≤ 2^(2*q) := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [show 2*(q+1) = 2*q + 2 by ring, pow_add]
    have : (3*(q+1)+3)^3 ≤ 4 * (3*q+3)^3 := by
      rw [show 3*(q+1)+3 = 3*(q+2) by ring, show 3*q+3 = 3*(q+1) by ring, mul_pow, mul_pow]
      have : (q+2)^3 ≤ 4*(q+1)^3 := by nlinarith [sq_nonneg (q+1), sq_nonneg q]
      nlinarith
    calc (3*(q+1)+3)^3 ≤ 4 * (3*q+3)^3 := this
      _ ≤ 4 * 2^(2*q) := by omega
      _ = 2^(2*q) * 2^2 := by ring

lemma cube_le (c : ℕ) (hc : 22 ≤ c) : c^3 ≤ 2^(c - c/3) := by
  have h1 := cube_aux (c/3) (by omega)
  have h2 : c^3 ≤ (3*(c/3)+3)^3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : 2^(2*(c/3)) ≤ 2^(c - c/3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma term_d (c j d : ℕ) (hc : Odd c) (h22 : 22 ≤ c) (hj2 : 2 ≤ j) (hj : j ≤ c - 1)
    (hd : d ∈ c.divisors) (hd1 : d ≠ 1) :
    |T c (fun i => (i:ℤ)^(c/d)) j| * 2^(c - c/3) ≤ (c:ℤ)^2 * A c j := by
  have hdc := Nat.dvd_of_mem_divisors hd
  have hdpos := Nat.pos_of_mem_divisors hd
  have hdodd : Odd d := Odd.of_dvd_nat hc hdc
  have hd3 : 3 ≤ d := by
    rcases hdodd with ⟨e, he⟩; omega
  have hA := A_nonneg c j
  set m := c / d with hmdef
  have hm3 : m ≤ c / 3 := Nat.div_le_div_left hd3 (by norm_num)
  have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hdc) hdpos
  have hc3 : c / 3 * 3 ≤ c := Nat.div_mul_le_self c 3
  have hTabs : 0 ≤ |T c (fun i => (i:ℤ)^m) j| := abs_nonneg _
  rcases Nat.eq_or_lt_of_le hm1 with h | h
  · rw [← h]
    have hb := coef_bd_one (c-1) j (by omega) hj2 (by omega)
    rw [show 1 + (c-1) = c by omega] at hb
    have hpow : (2:ℤ)^(c - c/3) ≤ 2^(c-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hcc : ((c-1 : ℕ) : ℤ) * ((c-1 : ℕ) : ℤ) ≤ (c:ℤ)^2 := by
      have : ((c-1 : ℕ) : ℤ) = (c:ℤ) - 1 := by push_cast [show 1 ≤ c by omega]; ring
      rw [this]; nlinarith
    calc |T c (fun i => (i:ℤ)^1) j| * 2^(c - c/3) ≤ |T c (fun i => (i:ℤ)^1) j| * 2^(c-1) :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ ≤ ((c-1 : ℕ) : ℤ) * ((c-1 : ℕ) : ℤ) * A c j := hb
      _ ≤ (c:ℤ)^2 * A c j := mul_le_mul_of_nonneg_right hcc hA
  · have hb := coef_bd m (c-m) j (by omega) (by omega) hj2 (by omega)
    rw [show m + (c-m) = c by omega] at hb
    have hpow : (2:ℤ)^(c - c/3) ≤ 2^(c-m) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hcc : ((j:ℤ)+1) * ((c-m : ℕ) : ℤ) ≤ (c:ℤ)^2 := by
      have e : ((c-m : ℕ) : ℤ) = (c:ℤ) - m := by push_cast [show m ≤ c by omega]; ring
      have : (j:ℤ) + 1 ≤ c := by exact_mod_cast (show j + 1 ≤ c by omega)
      have : (0:ℤ) ≤ (c:ℤ) - m := by rw [← e]; positivity
      have : (c:ℤ) - m ≤ c := by have : (0:ℤ) ≤ m := by positivity
                                 linarith
      rw [e]; nlinarith
    calc |T c (fun i => (i:ℤ)^m) j| * 2^(c - c/3) ≤ |T c (fun i => (i:ℤ)^m) j| * 2^(c-m) :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ ≤ ((j:ℤ)+1) * ((c-m : ℕ) : ℤ) * A c j := hb
      _ ≤ (c:ℤ)^2 * A c j := mul_le_mul_of_nonneg_right hcc hA

/-- The single-cycle inequalities for c ≥ 22, proved with the path lemma (no Gessel–Reutenauer). -/
theorem core_big (c : ℕ) (hc : Odd c) (h22 : 22 ≤ c) (j : ℕ) (hj2 : 2 ≤ j) (hj : j ≤ c - 1) :
    0 ≤ Q c 0 j ∧ Q c 0 j ≤ c * A c j := by
  rw [Q0_eq]
  have h1 : 1 ∈ c.divisors := by simp; omega
  rw [← Finset.add_sum_erase _ _ h1]
  simp only [ArithmeticFunction.moebius_apply_one, one_mul, Nat.div_one, T_pow]
  set R := ∑ d ∈ c.divisors.erase 1, (ArithmeticFunction.moebius d : ℤ) * T c (fun i => (i:ℤ)^(c/d)) j
  have hA := A_nonneg c j
  have hL : (0:ℤ) < 2^(c - c/3) := by positivity
  have hR : |R| * 2^(c - c/3) ≤ (c:ℤ)^3 * A c j := by
    calc |R| * 2^(c - c/3) ≤ (∑ d ∈ c.divisors.erase 1,
            |(ArithmeticFunction.moebius d : ℤ) * T c (fun i => (i:ℤ)^(c/d)) j|) * 2^(c - c/3) :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hL.le
      _ ≤ (∑ d ∈ c.divisors.erase 1, (c:ℤ)^2 * A c j) := by
          rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro d hd
          have hd1 := Finset.ne_of_mem_erase hd
          have hdm := Finset.mem_of_mem_erase hd
          have hmu : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := by
            have := ArithmeticFunction.abs_moebius_le_one (n := d); exact_mod_cast this
          rw [abs_mul]
          have ht := term_d c j d hc h22 hj2 hj hdm hd1
          have h0 : 0 ≤ |T c (fun i => (i:ℤ)^(c/d)) j| := abs_nonneg _
          calc |(ArithmeticFunction.moebius d : ℤ)| * |T c (fun i => (i:ℤ)^(c/d)) j| * 2^(c - c/3)
              ≤ 1 * |T c (fun i => (i:ℤ)^(c/d)) j| * 2^(c - c/3) := by
                apply mul_le_mul_of_nonneg_right _ hL.le
                exact mul_le_mul_of_nonneg_right hmu h0
            _ ≤ (c:ℤ)^2 * A c j := by rw [one_mul]; exact ht
      _ = ((c.divisors.erase 1).card : ℤ) * ((c:ℤ)^2 * A c j) := by simp
      _ ≤ (c:ℤ) * ((c:ℤ)^2 * A c j) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (c.divisors.erase 1).card ≤ c :=
            (Finset.card_erase_le).trans (Nat.card_divisors_le_self c)
          exact_mod_cast this
      _ = (c:ℤ)^3 * A c j := by ring
  have hcube : ((c:ℤ))^3 ≤ 2^(c - c/3) := by exact_mod_cast cube_le c h22
  have hRA : |R| ≤ A c j := by
    have : |R| * 2^(c - c/3) ≤ A c j * 2^(c - c/3) := by nlinarith
    exact le_of_mul_le_mul_right this hL
  have hc2 : (2:ℤ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
  constructor
  · linarith [neg_abs_le R]
  · have := le_abs_self R
    nlinarith


/-- The remaining single-cycle hypothesis: only the two inequalities on 2 ≤ j ≤ c-1. -/
def Core (n : ℕ) : Prop := ∀ c, Odd c → 3 ≤ c → 2*c+1 ≤ n → ∀ j, 2 ≤ j → j ≤ c - 1 →
  0 ≤ Q c 0 j ∧ Q c 0 j ≤ c * A c j

lemma Core_BaseN (n : ℕ) (h : Core n) : BaseN n := by
  intro c hc h3 hn j
  by_cases hj : 2 ≤ j ∧ j ≤ c - 1
  · obtain ⟨a, b⟩ := h c hc h3 hn j hj.1 hj.2
    exact ⟨a, b, fun h' => by omega⟩
  · have hz : Q c 0 j = 0 := by
      rcases Nat.lt_or_ge j 2 with h1 | h1
      · interval_cases j
        · exact Q_zero c 0 (by omega)
        · exact Q0_one c (by omega)
      · exact Q0_top c j hc h3 (by omega)
    rw [hz]
    exact ⟨le_refl _, by have := A_nonneg c j; positivity, fun _ => rfl⟩

/-- The single-cycle inequalities, checked by computation for c ≤ 21. -/
theorem core_small_hi : ∀ c : ℕ, c < 22 → ∀ j : ℕ, j < c → Q c 0 j ≤ (c:ℤ) * A c j := by decide +kernel

theorem core_small_lo : ∀ c : ℕ, c < 22 → 3 ≤ c → ∀ j : ℕ, j < c → 2 ≤ j → (0:ℤ) ≤ Q c 0 j := by
  decide +kernel

lemma core_small (c : ℕ) (h : c < 22) (hc : Odd c) (h3 : 3 ≤ c) (j : ℕ) (hj : j < c) (hj2 : 2 ≤ j) :
    0 ≤ Q c 0 j ∧ Q c 0 j ≤ c * A c j :=
  ⟨core_small_lo c h h3 j hj hj2, core_small_hi c h j hj⟩

lemma Core_upto (n : ℕ) (hn : n ≤ 43) : Core n := by
  intro c hc h3 hcn j hj1 hj2
  exact core_small c (by omega) hc h3 j (by omega) hj1

/-- Unconditional for n ≤ 43. -/
theorem right_half_upto (n k : ℕ) (hn4 : 4 ≤ n) (hn : n ≤ 43) (hk : 2 ≤ k) :
    ∑ j ∈ Icc 2 k, bpos n j ≤ ∑ j ∈ Icc 2 k, bneg n j :=
  right_half n k (Core_BaseN n (Core_upto n hn)) hn4 hk

/-- General n, assuming only the two single-cycle inequalities for the odd c with 23 ≤ c ≤ (n-1)/2
(equivalently: (1-x)^(c+1) Σ_j ψ_j(c) x^j has coefficients between 0 and c·A(c,j)). -/
theorem right_half_general (n k : ℕ) (hn4 : 4 ≤ n) (hk : 2 ≤ k)
    (hcore : ∀ c, Odd c → 22 ≤ c → 2*c+1 ≤ n → ∀ j, 2 ≤ j → j ≤ c - 1 →
      0 ≤ Q c 0 j ∧ Q c 0 j ≤ c * A c j) :
    ∑ j ∈ Icc 2 k, bpos n j ≤ ∑ j ∈ Icc 2 k, bneg n j := by
  apply right_half n k _ hn4 hk
  apply Core_BaseN
  intro c hc h3 hcn j hj1 hj2
  rcases Nat.lt_or_ge c 22 with h | h
  · exact core_small c h hc h3 j (by omega) hj1
  · exact hcore c hc h hcn j hj1 hj2

/-- The single-cycle inequalities hold for every odd c ≥ 3. -/
theorem core_all (c : ℕ) (hc : Odd c) (h3 : 3 ≤ c) (j : ℕ) (hj2 : 2 ≤ j) (hj : j ≤ c - 1) :
    0 ≤ Q c 0 j ∧ Q c 0 j ≤ c * A c j := by
  rcases Nat.lt_or_ge c 22 with h | h
  · exact core_small c h hc h3 j (by omega) hj2
  · exact core_big c hc h j hj2 hj

theorem Base_holds : Base := by
  intro c hc h3 j
  have := Core_BaseN (2*c+1) (fun c' hc' h3' _ j' hj1 hj2 => core_all c' hc' h3' j' hj1 hj2) c hc h3 le_rfl j
  exact this

/-- Right half of Archer's Conjecture 3.11 (Elizalde–Moore Conjecture 7.4), from the paper's
counting formulas, for all n ≥ 4 and k ≥ 2, with no further assumption. -/
theorem right_half_all (n k : ℕ) (hn4 : 4 ≤ n) (hk : 2 ≤ k) :
    ∑ j ∈ Icc 2 k, bpos n j ≤ ∑ j ∈ Icc 2 k, bneg n j :=
  right_half n k (Base_BaseN Base_holds n) hn4 hk

end SS

#print axioms SS.right_half_all
#print axioms SS.right_half_upto
