import Mathlib

/-!
# Cigler's determinants of binomial residues (arXiv 1902.10468, Conjectures 12, 13, 14)

AI-assisted proof (Claude)

* `Cigler.conj12`: Conjecture 12, for all finite sections of the triangular matrices.
* `Cigler.thm2`: formula (109) with the corrected sign; `Cigler.conj109_false`: (109) as printed fails at `k = 6`, `n = 4`.
* `Cigler.eq110`: formula (110). `Cigler.conj14`: Conjecture 14.

The linear identities behind them are proved by induction on the number of base-2 or base-3 digits.
-/

open Finset

namespace Cigler

/-! ### Two general lemmas -/

lemma sum_two (K : ℕ) (f : ℕ → ℤ) : ∑ k ∈ range (2 * K), f k = ∑ k ∈ range K, (f (2 * k) + f (2 * k + 1)) := by
  induction K with
  | zero => simp
  | succ K ih => rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

lemma sum_three (K : ℕ) (f : ℕ → ℤ) : ∑ k ∈ range (3 * K), f k = ∑ k ∈ range K, (f (3 * k) + f (3 * k + 1) + f (3 * k + 2)) := by
  induction K with
  | zero => simp
  | succ K ih => rw [show 3 * (K + 1) = 3 * K + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

/-- Lemma 1: determinants of lower Hessenberg matrices with unit superdiagonal -/
lemma hessenberg (r : ℕ → ℕ → ℤ) (u : ℕ → ℤ) (h1 : ∀ i, r i (i + 1) = 1) (h0 : ∀ i j, i + 1 < j → r i j = 0) (hu : u 0 = 1)
    (h : ∀ i, ∑ j ∈ range (i + 2), r i j * u j = 0) (n : ℕ) :
    (Matrix.of fun i j : Fin n => r i j).det = (-1) ^ n * u n := by
  cases n with
  | zero => simp [hu]
  | succ n =>
    set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j => r i j with hA
    have e1 := Matrix.det_updateCol_sum A 0 (fun j => u j)
    simp only [Fin.val_zero, hu, one_smul] at e1
    rw [← e1, Matrix.det_succ_column_zero, sum_eq_single (Fin.last n)]
    · have e2 : ((A.updateCol 0 fun k => ∑ i : Fin (n + 1), u i • A k i).submatrix (Fin.last n).succAbove Fin.succ).det = 1 := by
        have : ((A.updateCol 0 fun k => ∑ i : Fin (n + 1), u i • A k i).submatrix (Fin.last n).succAbove Fin.succ) = Matrix.of fun i j : Fin n => r i (j + 1) := by
          ext i j
          simp [Matrix.updateCol_apply, hA]
        rw [this, Matrix.det_of_lowerTriangular]
        · exact prod_eq_one fun i _ => h1 _
        · intro i j hij
          exact h0 _ _ (by have : (i : ℕ) < j := hij; omega)
      rw [e2, Matrix.updateCol_self]
      have e3 := h n
      rw [sum_range_succ, h1, one_mul] at e3
      have e4 : ∑ i : Fin (n + 1), u i • A (Fin.last n) i = ∑ j ∈ range (n + 1), r n j * u j := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => r n j * u j)]
        exact sum_congr rfl fun i _ => by simp [hA, mul_comm]
      rw [e4, Fin.val_last, pow_succ]; linear_combination (-1 : ℤ) ^ n * e3
    · intro i _ hi
      have hi' : (i : ℕ) < n := by
        have := i.2; have : (i : ℕ) ≠ n := fun h => hi (Fin.ext h); omega
      have e4 : ∑ j : Fin (n + 1), u j • A i j = 0 := by
        have e5 : ∑ j : Fin (n + 1), u j • A i j = ∑ j ∈ range (n + 1), r i j * u j := by
          rw [← Fin.sum_univ_eq_sum_range (fun j => r i j * u j)]
          exact sum_congr rfl fun i _ => by simp [hA, mul_comm]
        rw [e5, ← h i]
        symm
        refine sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_
        rw [mem_range, not_lt] at hj
        rw [h0 _ _ (by omega), zero_mul]
      rw [Matrix.updateCol_self, e4]; ring
    · intro h; exact absurd (mem_univ _) h

/-! ### Lucas's theorem in base 2 -/

/-- `binom(n, k) mod 2` as an integer -/
def β (n k : ℕ) : ℤ := ((n.choose k % 2 : ℕ) : ℤ)

lemma lucas (p n k : ℕ) [Fact p.Prime] {a b : ℕ} (ha : a < p) (hb : b < p) :
    (p * n + a).choose (p * k + b) ≡ a.choose b * n.choose k [MOD p] := by
  have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * n + a) (k := p * k + b) (p := p)
  have hp : 0 < p := by omega
  rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mul_add_div hp, Nat.mul_add_div hp,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, add_zero, add_zero] at this

lemma β00 (n k : ℕ) : β (2 * n) (2 * k) = β n k := by
  have := lucas 2 n k (a := 0) (b := 0) (by norm_num) (by norm_num)
  simp only [add_zero, Nat.choose_self, one_mul] at this
  unfold β; rw [this]
lemma β01 (n k : ℕ) : β (2 * n) (2 * k + 1) = 0 := by
  have := lucas 2 n k (a := 0) (b := 1) (by norm_num) (by norm_num)
  simp only [add_zero, Nat.choose_zero_succ, zero_mul] at this
  unfold β; rw [this]; rfl
lemma β10 (n k : ℕ) : β (2 * n + 1) (2 * k) = β n k := by
  have := lucas 2 n k (a := 1) (b := 0) (by norm_num) (by norm_num)
  simp only [add_zero, Nat.choose_zero_right, one_mul] at this
  unfold β; rw [this]
lemma β11 (n k : ℕ) : β (2 * n + 1) (2 * k + 1) = β n k := by
  have := lucas 2 n k (a := 1) (b := 1) (by norm_num) (by norm_num)
  simp only [Nat.choose_self, one_mul] at this
  unfold β; rw [this]
lemma β_lt {n k : ℕ} (h : n < k) : β n k = 0 := by simp [β, Nat.choose_eq_zero_of_lt h]
lemma β_self (n : ℕ) : β n n = 1 := by simp [β]

/-! ### Conjecture 12: four products, one halving step -/

def P (K i j : ℕ) : ℤ := ∑ k ∈ range K, β (i + k) (2 * k) * β (2 * k) (k + j)
def Q (K i j : ℕ) : ℤ := ∑ k ∈ range K, β (i + k) (2 * k + 1) * β (2 * k + 1) (k + j + 1)
def R (K i j : ℕ) : ℤ := ∑ k ∈ range K, β (i + k) (2 * k) * β (2 * k) (k + j + 1)
def T (K i j : ℕ) : ℤ := ∑ k ∈ range K, β (i + k + 1) (2 * k + 1) * β (2 * k + 1) (k + j + 1)

section
variable (i k j : ℕ)
lemma b00 : β (2 * i + 2 * k) (2 * (2 * k)) = β (i + k) (2 * k) := by rw [← mul_add, β00]
lemma b01 : β (2 * i + (2 * k + 1)) (2 * (2 * k + 1)) = β (i + k) (2 * k + 1) := by rw [← add_assoc, ← mul_add, β10]
lemma b10 : β (2 * i + 1 + 2 * k) (2 * (2 * k)) = β (i + k) (2 * k) := by rw [show 2 * i + 1 + 2 * k = 2 * (i + k) + 1 by ring, β10]
lemma b11 : β (2 * i + 1 + (2 * k + 1)) (2 * (2 * k + 1)) = β (i + k + 1) (2 * k + 1) := by
  rw [show 2 * i + 1 + (2 * k + 1) = 2 * (i + k + 1) by ring, β00]
lemma e00 : β (2 * i + 2 * k) (2 * (2 * k) + 1) = 0 := by rw [← mul_add, β01]
lemma e01 : β (2 * i + (2 * k + 1)) (2 * (2 * k + 1) + 1) = β (i + k) (2 * k + 1) := by rw [← add_assoc, ← mul_add, β11]
lemma e10 : β (2 * i + 1 + 2 * k) (2 * (2 * k) + 1) = β (i + k) (2 * k) := by rw [show 2 * i + 1 + 2 * k = 2 * (i + k) + 1 by ring, β11]
lemma e11 : β (2 * i + 1 + (2 * k + 1)) (2 * (2 * k + 1) + 1) = 0 := by
  rw [show 2 * i + 1 + (2 * k + 1) = 2 * (i + k + 1) by ring, β01]
lemma f00 : β (2 * i + 2 * k + 1) (2 * (2 * k) + 1) = β (i + k) (2 * k) := by rw [← mul_add, β11]
lemma f01 : β (2 * i + (2 * k + 1) + 1) (2 * (2 * k + 1) + 1) = 0 := by rw [show 2 * i + (2 * k + 1) + 1 = 2 * (i + k + 1) by ring, β01]
lemma f10 : β (2 * i + 1 + 2 * k + 1) (2 * (2 * k) + 1) = 0 := by rw [show 2 * i + 1 + 2 * k + 1 = 2 * (i + k + 1) by ring, β01]
lemma f11 : β (2 * i + 1 + (2 * k + 1) + 1) (2 * (2 * k + 1) + 1) = β (i + k + 1) (2 * k + 1) := by
  rw [show 2 * i + 1 + (2 * k + 1) + 1 = 2 * (i + k + 1) + 1 by ring, β11]
lemma h00 : β (2 * (2 * k)) (2 * k + 2 * j) = β (2 * k) (k + j) := by rw [← mul_add, β00]
lemma h01 : β (2 * (2 * k)) (2 * k + (2 * j + 1)) = 0 := by rw [← add_assoc, ← mul_add, β01]
lemma h10 : β (2 * (2 * k + 1)) (2 * k + 1 + 2 * j) = 0 := by rw [show 2 * k + 1 + 2 * j = 2 * (k + j) + 1 by ring, β01]
lemma h11 : β (2 * (2 * k + 1)) (2 * k + 1 + (2 * j + 1)) = β (2 * k + 1) (k + j + 1) := by
  rw [show 2 * k + 1 + (2 * j + 1) = 2 * (k + j + 1) by ring, β00]
lemma g00 : β (2 * (2 * k)) (2 * k + 2 * j + 1) = 0 := by rw [← mul_add, β01]
lemma g01 : β (2 * (2 * k)) (2 * k + (2 * j + 1) + 1) = β (2 * k) (k + j + 1) := by rw [show 2 * k + (2 * j + 1) + 1 = 2 * (k + j + 1) by ring, β00]
lemma g10 : β (2 * (2 * k + 1)) (2 * k + 1 + 2 * j + 1) = β (2 * k + 1) (k + j + 1) := by rw [show 2 * k + 1 + 2 * j + 1 = 2 * (k + j + 1) by ring, β00]
lemma g11 : β (2 * (2 * k + 1)) (2 * k + 1 + (2 * j + 1) + 1) = 0 := by rw [show 2 * k + 1 + (2 * j + 1) + 1 = 2 * (k + j + 1) + 1 by ring, β01]
lemma a00 : β (2 * (2 * k) + 1) (2 * k + 2 * j + 1) = β (2 * k) (k + j) := by rw [← mul_add, β11]
lemma a01 : β (2 * (2 * k) + 1) (2 * k + (2 * j + 1) + 1) = β (2 * k) (k + j + 1) := by rw [show 2 * k + (2 * j + 1) + 1 = 2 * (k + j + 1) by ring, β10]
lemma a10 : β (2 * (2 * k + 1) + 1) (2 * k + 1 + 2 * j + 1) = β (2 * k + 1) (k + j + 1) := by rw [show 2 * k + 1 + 2 * j + 1 = 2 * (k + j + 1) by ring, β10]
lemma a11 : β (2 * (2 * k + 1) + 1) (2 * k + 1 + (2 * j + 1) + 1) = β (2 * k + 1) (k + j + 1) := by rw [show 2 * k + 1 + (2 * j + 1) + 1 = 2 * (k + j + 1) + 1 by ring, β11]
end

local macro "halve" : tactic => `(tactic| (
  simp only [sum_two, b00, b01, b10, b11, e00, e01, e10, e11, f00, f01, f10, f11, h00, h01, h10, h11, g00, g01, g10, g11, a00, a01, a10, a11,
    mul_zero, zero_mul, add_zero, zero_add, sum_add_distrib, sum_const_zero]))

lemma parity (n : ℕ) : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩

lemma four (L : ℕ) : ∀ i j, i < 2 ^ L → P (2 ^ L) i j = T (2 ^ L) i j ∧ R (2 ^ L) i j = Q (2 ^ L) i j ∧
    P (2 ^ L) i j - Q (2 ^ L) i j = if i = j then 1 else 0 := by
  induction L with
  | zero =>
    intro i j hi
    obtain rfl : i = 0 := by simpa using hi
    cases j with
    | zero => simp [P, Q, R, T, β]
    | succ j => simp [P, Q, R, T, β, Nat.choose_eq_zero_of_lt]
  | succ L ih =>
    intro i j hi
    rw [pow_succ, mul_comm] at hi ⊢
    obtain ⟨i, rfl | rfl⟩ := parity i <;> obtain ⟨j, rfl | rfl⟩ := parity j
    · obtain ⟨x, y, z⟩ := ih i j (by omega)
      have e : (if 2 * i = 2 * j then (1 : ℤ) else 0) = if i = j then 1 else 0 := by congr 1; simp
      rw [e, ← z]
      simp only [P, Q, R, T] at x y ⊢
      halve
      refine ⟨?_, ?_, ?_⟩ <;> first | trivial | linarith
    · obtain ⟨x, y, z⟩ := ih i j (by omega)
      rw [if_neg (by omega)]
      simp only [P, Q, R, T] at x y ⊢
      halve
      refine ⟨?_, ?_, ?_⟩ <;> first | trivial | linarith
    · obtain ⟨x, y, z⟩ := ih i j (by omega)
      rw [if_neg (by omega)]
      simp only [P, Q, R, T] at x y ⊢
      halve
      refine ⟨?_, ?_, ?_⟩ <;> first | trivial | linarith
    · obtain ⟨x, y, z⟩ := ih i j (by omega)
      have e : (if 2 * i + 1 = 2 * j + 1 then (1 : ℤ) else 0) = if i = j then 1 else 0 := by congr 1; simp
      rw [e, ← z]
      simp only [P, Q, R, T] at x y ⊢
      halve
      refine ⟨?_, ?_, ?_⟩ <;> first | trivial | linarith

/-- the linear form of Conjecture 12 -/
lemma conj12_sum (L i j : ℕ) (hi : i < 2 ^ L) :
    ∑ k ∈ range (2 ^ L), (-1) ^ (i + k) * β (i + k) (2 * k) * β (2 * k + 1) (k + j + 1) = if i = j then 1 else 0 := by
  cases L with
  | zero =>
    obtain rfl : i = 0 := by simpa using hi
    cases j with
    | zero => simp [β]
    | succ j => simp [β, Nat.choose_eq_zero_of_lt]
  | succ L =>
    rw [pow_succ, mul_comm] at hi ⊢
    have s0 : ∀ m : ℕ, (-1 : ℤ) ^ (2 * m) = 1 := fun m => by simp
    have s1 : ∀ m : ℕ, (-1 : ℤ) ^ (2 * m + 1) = -1 := fun m => by simp [pow_succ]
    have t1 : ∀ i k : ℕ, (-1 : ℤ) ^ (2 * i + 2 * k) = 1 := fun i k => by rw [← mul_add, s0]
    have t2 : ∀ i k : ℕ, (-1 : ℤ) ^ (2 * i + (2 * k + 1)) = -1 := fun i k => by rw [← add_assoc, ← mul_add, s1]
    have t3 : ∀ i k : ℕ, (-1 : ℤ) ^ (2 * i + 1 + 2 * k) = -1 := fun i k => by rw [show 2 * i + 1 + 2 * k = 2 * (i + k) + 1 by ring, s1]
    have t4 : ∀ i k : ℕ, (-1 : ℤ) ^ (2 * i + 1 + (2 * k + 1)) = 1 := fun i k => by rw [show 2 * i + 1 + (2 * k + 1) = 2 * (i + k + 1) by ring, s0]
    obtain ⟨i, rfl | rfl⟩ := parity i <;> obtain ⟨j, rfl | rfl⟩ := parity j <;> obtain ⟨x, y, z⟩ := four L i j (by omega)
    · have e : (if 2 * i = 2 * j then (1 : ℤ) else 0) = if i = j then 1 else 0 := by congr 1; simp
      rw [e, ← z]; simp only [P, Q]
      simp only [sum_two, t1, t2, b00, b01, a00, a10, one_mul, neg_mul, sum_add_distrib, sum_neg_distrib]; ring
    · rw [if_neg (by omega)]; simp only [R, Q] at y
      simp only [sum_two, t1, t2, b00, b01, a01, a11, one_mul, neg_mul, sum_add_distrib, sum_neg_distrib]; linarith
    · rw [if_neg (by omega)]; simp only [P, T] at x
      simp only [sum_two, t3, t4, b10, b11, a00, a10, one_mul, neg_mul, sum_add_distrib, sum_neg_distrib]; linarith
    · have e : (if 2 * i + 1 = 2 * j + 1 then (1 : ℤ) else 0) = if i = j then 1 else 0 := by congr 1; simp
      rw [e, ← z]; simp only [P, Q]; simp only [R, Q] at y; simp only [P, T] at x
      simp only [sum_two, t3, t4, b10, b11, a01, a11, one_mul, neg_mul, sum_add_distrib, sum_neg_distrib]; linarith

/-! ### Conjecture 13, first part: three sums, all equal to 1 -/

def A0 (K i k : ℕ) : ℤ := ∑ j ∈ range K, β (i + j + k) (2 * j + k) * β (2 * j + k) j
def A1 (K i k : ℕ) : ℤ := ∑ j ∈ range K, β (i + j + k + 1) (2 * j + k) * β (2 * j + k) j
def B1 (K i k : ℕ) : ℤ := ∑ j ∈ range K, β (i + j + k + 1) (2 * j + k + 1) * β (2 * j + k + 1) j

lemma βe (n k m l : ℕ) (a b : ℕ) (hn : n = 2 * m + a) (hk : k = 2 * l + b) (h : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1)) :
    β n k = β m l := by
  subst hn; subst hk
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [β00 m l, β10 m l, β11 m l]
lemma βz (n k m l : ℕ) (hn : n = 2 * m) (hk : k = 2 * l + 1) : β n k = 0 := by subst hn; subst hk; exact β01 m l

lemma ones (L : ℕ) : ∀ i k, i < 2 ^ L → k < 2 ^ L → A0 (2 ^ L) i k = 1 ∧ A1 (2 ^ L) i k = 1 ∧ B1 (2 ^ L) i k = 1 := by
  induction L with
  | zero =>
    intro i k hi hk
    obtain rfl : i = 0 := by simpa using hi
    obtain rfl : k = 0 := by simpa using hk
    simp [A0, A1, B1, β]
  | succ L ih =>
    intro i k hi hk
    rw [pow_succ, mul_comm] at hi hk ⊢
    obtain ⟨i, rfl | rfl⟩ := parity i <;> obtain ⟨k, rfl | rfl⟩ := parity k <;> obtain ⟨x, y, z⟩ := ih i k (by omega) (by omega)
    · refine ⟨?_, ?_, ?_⟩
      · have e0 : ∀ j, β (2 * i + 2 * j + 2 * k) (2 * (2 * j) + 2 * k) * β (2 * (2 * j) + 2 * k) (2 * j) = β (i + j + k) (2 * j + k) * β (2 * j + k) j := fun j => by rw [βe (2 * i + 2 * j + 2 * k) (2 * (2 * j) + 2 * k) (i + j + k) (2 * j + k) 0 0 (by ring) (by ring) (by simp), βe (2 * (2 * j) + 2 * k) (2 * j) (2 * j + k) j 0 0 (by ring) (by ring) (by simp)]
        have e1 : ∀ j, β (2 * i + (2 * j + 1) + 2 * k) (2 * (2 * j + 1) + 2 * k) * β (2 * (2 * j + 1) + 2 * k) (2 * j + 1) = 0 := fun j => by rw [βz (2 * (2 * j + 1) + 2 * k) (2 * j + 1) (2 * j + k + 1) j (by ring) (by ring), mul_zero]
        rw [← x]; unfold A0 ; rw [sum_two]; exact sum_congr rfl fun j _ => by rw [e0, e1]; ring
      · have e0 : ∀ j, β (2 * i + 2 * j + 2 * k + 1) (2 * (2 * j) + 2 * k) * β (2 * (2 * j) + 2 * k) (2 * j) = β (i + j + k) (2 * j + k) * β (2 * j + k) j := fun j => by rw [βe (2 * i + 2 * j + 2 * k + 1) (2 * (2 * j) + 2 * k) (i + j + k) (2 * j + k) 1 0 (by ring) (by ring) (by simp), βe (2 * (2 * j) + 2 * k) (2 * j) (2 * j + k) j 0 0 (by ring) (by ring) (by simp)]
        have e1 : ∀ j, β (2 * i + (2 * j + 1) + 2 * k + 1) (2 * (2 * j + 1) + 2 * k) * β (2 * (2 * j + 1) + 2 * k) (2 * j + 1) = 0 := fun j => by rw [βz (2 * (2 * j + 1) + 2 * k) (2 * j + 1) (2 * j + k + 1) j (by ring) (by ring), mul_zero]
        rw [← x]; unfold A1 A0; rw [sum_two]; exact sum_congr rfl fun j _ => by rw [e0, e1]; ring
      · have e0 : ∀ j, β (2 * i + 2 * j + 2 * k + 1) (2 * (2 * j) + 2 * k + 1) * β (2 * (2 * j) + 2 * k + 1) (2 * j) = β (i + j + k) (2 * j + k) * β (2 * j + k) j := fun j => by rw [βe (2 * i + 2 * j + 2 * k + 1) (2 * (2 * j) + 2 * k + 1) (i + j + k) (2 * j + k) 1 1 (by ring) (by ring) (by simp), βe (2 * (2 * j) + 2 * k + 1) (2 * j) (2 * j + k) j 1 0 (by ring) (by ring) (by simp)]
        have e1 : ∀ j, β (2 * i + (2 * j + 1) + 2 * k + 1) (2 * (2 * j + 1) + 2 * k + 1) * β (2 * (2 * j + 1) + 2 * k + 1) (2 * j + 1) = 0 := fun j => by rw [βz (2 * i + (2 * j + 1) + 2 * k + 1) (2 * (2 * j + 1) + 2 * k + 1) (i + j + k + 1) (2 * j + k + 1) (by ring) (by ring), zero_mul]
        rw [← x]; unfold B1 A0; rw [sum_two]; exact sum_congr rfl fun j _ => by rw [e0, e1]; ring
    · refine ⟨?_, ?_, ?_⟩
      · have e0 : ∀ j, β (2 * i + 2 * j + (2 * k + 1)) (2 * (2 * j) + (2 * k + 1)) * β (2 * (2 * j) + (2 * k + 1)) (2 * j) = β (i + j + k) (2 * j + k) * β (2 * j + k) j := fun j => by rw [βe (2 * i + 2 * j + (2 * k + 1)) (2 * (2 * j) + (2 * k + 1)) (i + j + k) (2 * j + k) 1 1 (by ring) (by ring) (by simp), βe (2 * (2 * j) + (2 * k + 1)) (2 * j) (2 * j + k) j 1 0 (by ring) (by ring) (by simp)]
        have e1 : ∀ j, β (2 * i + (2 * j + 1) + (2 * k + 1)) (2 * (2 * j + 1) + (2 * k + 1)) * β (2 * (2 * j + 1) + (2 * k + 1)) (2 * j + 1) = 0 := fun j => by rw [βz (2 * i + (2 * j + 1) + (2 * k + 1)) (2 * (2 * j + 1) + (2 * k + 1)) (i + j + k + 1) (2 * j + k + 1) (by ring) (by ring), zero_mul]
        rw [← x]; unfold A0 ; rw [sum_two]; exact sum_congr rfl fun j _ => by rw [e0, e1]; ring
      · have e0 : ∀ j, β (2 * i + 2 * j + (2 * k + 1) + 1) (2 * (2 * j) + (2 * k + 1)) * β (2 * (2 * j) + (2 * k + 1)) (2 * j) = 0 := fun j => by rw [βz (2 * i + 2 * j + (2 * k + 1) + 1) (2 * (2 * j) + (2 * k + 1)) (i + j + k + 1) (2 * j + k) (by ring) (by ring), zero_mul]
        have e1 : ∀ j, β (2 * i + (2 * j + 1) + (2 * k + 1) + 1) (2 * (2 * j + 1) + (2 * k + 1)) * β (2 * (2 * j + 1) + (2 * k + 1)) (2 * j + 1) = β (i + j + k + 1) (2 * j + k + 1) * β (2 * j + k + 1) j := fun j => by rw [βe (2 * i + (2 * j + 1) + (2 * k + 1) + 1) (2 * (2 * j + 1) + (2 * k + 1)) (i + j + k + 1) (2 * j + k + 1) 1 1 (by ring) (by ring) (by simp), βe (2 * (2 * j + 1) + (2 * k + 1)) (2 * j + 1) (2 * j + k + 1) j 1 1 (by ring) (by ring) (by simp)]
        rw [← z]; unfold A1 B1; rw [sum_two]; exact sum_congr rfl fun j _ => by rw [e0, e1]; ring
      · have e0 : ∀ j, β (2 * i + 2 * j + (2 * k + 1) + 1) (2 * (2 * j) + (2 * k + 1) + 1) * β (2 * (2 * j) + (2 * k + 1) + 1) (2 * j) = β (i + j + k + 1) (2 * j + k + 1) * β (2 * j + k + 1) j := fun j => by rw [βe (2 * i + 2 * j + (2 * k + 1) + 1) (2 * (2 * j) + (2 * k + 1) + 1) (i + j + k + 1) (2 * j + k + 1) 0 0 (by ring) (by ring) (by simp), βe (2 * (2 * j) + (2 * k + 1) + 1) (2 * j) (2 * j + k + 1) j 0 0 (by ring) (by ring) (by simp)]
        have e1 : ∀ j, β (2 * i + (2 * j + 1) + (2 * k + 1) + 1) (2 * (2 * j + 1) + (2 * k + 1) + 1) * β (2 * (2 * j + 1) + (2 * k + 1) + 1) (2 * j + 1) = 0 := fun j => by rw [βz (2 * (2 * j + 1) + (2 * k + 1) + 1) (2 * j + 1) (2 * j + k + 2) j (by ring) (by ring), mul_zero]
        rw [← z]; unfold B1 ; rw [sum_two]; exact sum_congr rfl fun j _ => by rw [e0, e1]; ring
    · refine ⟨?_, ?_, ?_⟩
      · have e0 : ∀ j, β ((2 * i + 1) + 2 * j + 2 * k) (2 * (2 * j) + 2 * k) * β (2 * (2 * j) + 2 * k) (2 * j) = β (i + j + k) (2 * j + k) * β (2 * j + k) j := fun j => by rw [βe ((2 * i + 1) + 2 * j + 2 * k) (2 * (2 * j) + 2 * k) (i + j + k) (2 * j + k) 1 0 (by ring) (by ring) (by simp), βe (2 * (2 * j) + 2 * k) (2 * j) (2 * j + k) j 0 0 (by ring) (by ring) (by simp)]
        have e1 : ∀ j, β ((2 * i + 1) + (2 * j + 1) + 2 * k) (2 * (2 * j + 1) + 2 * k) * β (2 * (2 * j + 1) + 2 * k) (2 * j + 1) = 0 := fun j => by rw [βz (2 * (2 * j + 1) + 2 * k) (2 * j + 1) (2 * j + k + 1) j (by ring) (by ring), mul_zero]
        rw [← x]; unfold A0 ; rw [sum_two]; exact sum_congr rfl fun j _ => by rw [e0, e1]; ring
      · have e0 : ∀ j, β ((2 * i + 1) + 2 * j + 2 * k + 1) (2 * (2 * j) + 2 * k) * β (2 * (2 * j) + 2 * k) (2 * j) = β (i + j + k + 1) (2 * j + k) * β (2 * j + k) j := fun j => by rw [βe ((2 * i + 1) + 2 * j + 2 * k + 1) (2 * (2 * j) + 2 * k) (i + j + k + 1) (2 * j + k) 0 0 (by ring) (by ring) (by simp), βe (2 * (2 * j) + 2 * k) (2 * j) (2 * j + k) j 0 0 (by ring) (by ring) (by simp)]
        have e1 : ∀ j, β ((2 * i + 1) + (2 * j + 1) + 2 * k + 1) (2 * (2 * j + 1) + 2 * k) * β (2 * (2 * j + 1) + 2 * k) (2 * j + 1) = 0 := fun j => by rw [βz (2 * (2 * j + 1) + 2 * k) (2 * j + 1) (2 * j + k + 1) j (by ring) (by ring), mul_zero]
        rw [← y]; unfold A1 ; rw [sum_two]; exact sum_congr rfl fun j _ => by rw [e0, e1]; ring
      · have e0 : ∀ j, β ((2 * i + 1) + 2 * j + 2 * k + 1) (2 * (2 * j) + 2 * k + 1) * β (2 * (2 * j) + 2 * k + 1) (2 * j) = 0 := fun j => by rw [βz ((2 * i + 1) + 2 * j + 2 * k + 1) (2 * (2 * j) + 2 * k + 1) (i + j + k + 1) (2 * j + k) (by ring) (by ring), zero_mul]
        have e1 : ∀ j, β ((2 * i + 1) + (2 * j + 1) + 2 * k + 1) (2 * (2 * j + 1) + 2 * k + 1) * β (2 * (2 * j + 1) + 2 * k + 1) (2 * j + 1) = β (i + j + k + 1) (2 * j + k + 1) * β (2 * j + k + 1) j := fun j => by rw [βe ((2 * i + 1) + (2 * j + 1) + 2 * k + 1) (2 * (2 * j + 1) + 2 * k + 1) (i + j + k + 1) (2 * j + k + 1) 1 1 (by ring) (by ring) (by simp), βe (2 * (2 * j + 1) + 2 * k + 1) (2 * j + 1) (2 * j + k + 1) j 1 1 (by ring) (by ring) (by simp)]
        rw [← z]; unfold B1 ; rw [sum_two]; exact sum_congr rfl fun j _ => by rw [e0, e1]; ring
    · refine ⟨?_, ?_, ?_⟩
      · have e0 : ∀ j, β ((2 * i + 1) + 2 * j + (2 * k + 1)) (2 * (2 * j) + (2 * k + 1)) * β (2 * (2 * j) + (2 * k + 1)) (2 * j) = 0 := fun j => by rw [βz ((2 * i + 1) + 2 * j + (2 * k + 1)) (2 * (2 * j) + (2 * k + 1)) (i + j + k + 1) (2 * j + k) (by ring) (by ring), zero_mul]
        have e1 : ∀ j, β ((2 * i + 1) + (2 * j + 1) + (2 * k + 1)) (2 * (2 * j + 1) + (2 * k + 1)) * β (2 * (2 * j + 1) + (2 * k + 1)) (2 * j + 1) = β (i + j + k + 1) (2 * j + k + 1) * β (2 * j + k + 1) j := fun j => by rw [βe ((2 * i + 1) + (2 * j + 1) + (2 * k + 1)) (2 * (2 * j + 1) + (2 * k + 1)) (i + j + k + 1) (2 * j + k + 1) 1 1 (by ring) (by ring) (by simp), βe (2 * (2 * j + 1) + (2 * k + 1)) (2 * j + 1) (2 * j + k + 1) j 1 1 (by ring) (by ring) (by simp)]
        rw [← z]; unfold A0 B1; rw [sum_two]; exact sum_congr rfl fun j _ => by rw [e0, e1]; ring
      · have e0 : ∀ j, β ((2 * i + 1) + 2 * j + (2 * k + 1) + 1) (2 * (2 * j) + (2 * k + 1)) * β (2 * (2 * j) + (2 * k + 1)) (2 * j) = β (i + j + k + 1) (2 * j + k) * β (2 * j + k) j := fun j => by rw [βe ((2 * i + 1) + 2 * j + (2 * k + 1) + 1) (2 * (2 * j) + (2 * k + 1)) (i + j + k + 1) (2 * j + k) 1 1 (by ring) (by ring) (by simp), βe (2 * (2 * j) + (2 * k + 1)) (2 * j) (2 * j + k) j 1 0 (by ring) (by ring) (by simp)]
        have e1 : ∀ j, β ((2 * i + 1) + (2 * j + 1) + (2 * k + 1) + 1) (2 * (2 * j + 1) + (2 * k + 1)) * β (2 * (2 * j + 1) + (2 * k + 1)) (2 * j + 1) = 0 := fun j => by rw [βz ((2 * i + 1) + (2 * j + 1) + (2 * k + 1) + 1) (2 * (2 * j + 1) + (2 * k + 1)) (i + j + k + 2) (2 * j + k + 1) (by ring) (by ring), zero_mul]
        rw [← y]; unfold A1 ; rw [sum_two]; exact sum_congr rfl fun j _ => by rw [e0, e1]; ring
      · have e0 : ∀ j, β ((2 * i + 1) + 2 * j + (2 * k + 1) + 1) (2 * (2 * j) + (2 * k + 1) + 1) * β (2 * (2 * j) + (2 * k + 1) + 1) (2 * j) = β (i + j + k + 1) (2 * j + k + 1) * β (2 * j + k + 1) j := fun j => by rw [βe ((2 * i + 1) + 2 * j + (2 * k + 1) + 1) (2 * (2 * j) + (2 * k + 1) + 1) (i + j + k + 1) (2 * j + k + 1) 1 0 (by ring) (by ring) (by simp), βe (2 * (2 * j) + (2 * k + 1) + 1) (2 * j) (2 * j + k + 1) j 0 0 (by ring) (by ring) (by simp)]
        have e1 : ∀ j, β ((2 * i + 1) + (2 * j + 1) + (2 * k + 1) + 1) (2 * (2 * j + 1) + (2 * k + 1) + 1) * β (2 * (2 * j + 1) + (2 * k + 1) + 1) (2 * j + 1) = 0 := fun j => by rw [βz (2 * (2 * j + 1) + (2 * k + 1) + 1) (2 * j + 1) (2 * j + k + 2) j (by ring) (by ring), mul_zero]
        rw [← z]; unfold B1 ; rw [sum_two]; exact sum_congr rfl fun j _ => by rw [e0, e1]; ring

end Cigler

open Finset

namespace Cigler

/-- binomial coefficient with an integer lower index, `0` if that is negative -/
def bz (n : ℕ) (k : ℤ) : ℕ := if k < 0 then 0 else n.choose k.toNat

/-- `C_n^{(k)} = k/(n+k) · binom(2n+k-1, n)` for `k ≥ 1` (see `cat_spec`) -/
def cat (k n : ℕ) : ℕ := k * (2 * n + k - 1).choose n / (n + k)

/-- the same with an integer index, `0` if that is negative -/
def catz (k : ℕ) (n : ℤ) : ℕ := if n < 0 then 0 else cat k n.toNat

lemma cat_add (k n : ℕ) (hk : 1 ≤ k) : (n + k) * cat k n = k * (2 * n + k - 1).choose n ∧
    cat k n + (if n = 0 then 0 else (2 * n + k - 1).choose (n - 1)) = (2 * n + k - 1).choose n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  cases n with
  | zero => simp [cat]
  | succ n =>
    have e : 2 * (n + 1) + (1 + k) - 1 = 2 * n + k + 2 := by omega
    rw [cat, e, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    have h := Nat.choose_succ_right_eq (2 * n + k + 2) n
    rw [show 2 * n + k + 2 - n = n + k + 2 by omega] at h
    set a := (2 * n + k + 2).choose (n + 1)
    set b := (2 * n + k + 2).choose n
    have hab : b ≤ a := by
      by_contra hc
      have : a * (n + 1) ≤ b * (n + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hab
    have h2 : (1 + k) * a = (n + 1 + (1 + k)) * c := by rw [hc] at h ⊢; nlinarith
    rw [h2, Nat.mul_div_cancel_left _ (by omega)]
    exact ⟨rfl, by omega⟩

theorem cat_spec (k n : ℕ) (hk : 1 ≤ k) : ((cat k n : ℕ) : ℚ) = k / (n + k) * (2 * n + k - 1).choose n := by
  have h := (cat_add k n hk).1
  have h2 : ((n : ℚ) + k) ≠ 0 := by positivity
  have h3 : ((n : ℚ) + k) * cat k n = k * (2 * n + k - 1).choose n := by exact_mod_cast h
  field_simp; linarith

lemma cat_mod (k n : ℕ) (hk : 1 ≤ k) : ((cat k n % 2 : ℕ) : ℤ) = β (2 * n + k) n := by
  have h := (cat_add k n hk).2
  unfold β; congr 1
  cases n with
  | zero => simp at h; simp [h]
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel] at h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 2 * (n + 1) + (1 + k) - 1 = 2 * n + k + 2 by omega] at h
    rw [show 2 * (n + 1) + (1 + k) = 2 * n + k + 2 + 1 by ring, Nat.choose_succ_succ, Nat.succ_eq_add_one]
    omega

/-! ### Conjecture 12 -/

/-- the matrix `(-1)^(i-j) (binom(i+j, i-j) mod 2)` -/
def M12 (N : ℕ) : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j => (-1) ^ ((i : ℕ) + j) * ((bz (i + j) ((i : ℤ) - j) % 2 : ℕ) : ℤ)
/-- the matrix `C_{i-j}^{(2j+1)} mod 2` -/
def I12 (N : ℕ) : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j => ((catz (2 * j + 1) ((i : ℤ) - j) % 2 : ℕ) : ℤ)

lemma bz_b (i j : ℕ) : ((bz (i + j) ((i : ℤ) - j) % 2 : ℕ) : ℤ) = β (i + j) (2 * j) := by
  unfold bz β
  split_ifs with h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
  · rw [show ((i : ℤ) - j).toNat = i - j by omega, ← Nat.choose_symm (by omega : i - j ≤ i + j), show i + j - (i - j) = 2 * j by omega]

lemma catz_a (i j : ℕ) : ((catz (2 * j + 1) ((i : ℤ) - j) % 2 : ℕ) : ℤ) = β (2 * i + 1) (i + j + 1) := by
  unfold catz
  split_ifs with h
  · rw [β_lt (by omega)]; rfl
  · rw [show ((i : ℤ) - j).toNat = i - j by omega, cat_mod _ _ (by omega), show 2 * (i - j) + (2 * j + 1) = 2 * i + 1 by omega]
    unfold β
    rw [← Nat.choose_symm (by omega : i - j ≤ 2 * i + 1), show 2 * i + 1 - (i - j) = i + j + 1 by omega]

/-- **Conjecture 12** (for all finite sections of the infinite triangular matrices) -/
theorem conj12 (N : ℕ) : M12 N * I12 N = 1 ∧ I12 N * M12 N = 1 := by
  have h : M12 N * I12 N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hN : N < 2 ^ N := Nat.lt_two_pow_self
    have h1 := conj12_sum N i j (i.2.trans hN)
    have e : (if (i : ℕ) = j then (1 : ℤ) else 0) = if i = j then 1 else 0 := by simp [Fin.ext_iff]
    rw [← e, ← h1]
    simp only [M12, I12, Matrix.of_apply, bz_b, catz_a]
    rw [Fin.sum_univ_eq_sum_range (fun k => (-1) ^ ((i : ℕ) + k) * β (i + k) (2 * k) * β (2 * k + 1) (k + j + 1))]
    refine sum_subset (range_subset_range.2 hN.le) fun k _ hk => ?_
    rw [mem_range, not_lt] at hk
    rw [β_lt (by have := i.2; omega : (i : ℕ) + k < 2 * k)]; ring
  exact ⟨h, mul_eq_one_comm.1 h⟩

/-! ### Conjecture 13, first part, with the corrected sign -/

/-- the matrix of (109) -/
def M109 (k n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => ((bz (i + j + k) ((i : ℤ) - j + 1) % 2 : ℕ) : ℤ)

/-- the corrected sign -/
def sg (n k : ℕ) : ℤ := if Even k ∧ padicValNat 2 n ≤ padicValNat 2 k then -1 else 1

def u (k j : ℕ) : ℤ := if j = 0 then 1 else (-1) ^ j * (sg j k * β (2 * j + k) j)

def tt (j k : ℕ) : ℤ := if j ≠ 0 ∧ padicValNat 2 j ≤ padicValNat 2 k then -1 else 1

lemma pv_even (j : ℕ) (h : j ≠ 0) : padicValNat 2 (2 * j) = padicValNat 2 j + 1 := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, padicValNat.mul (by norm_num) h, padicValNat.self (by norm_num), add_comm]
lemma pv_odd (j : ℕ) : padicValNat 2 (2 * j + 1) = 0 := by
  rw [Nat.padicValNat_def]; exact padicValNat.eq_zero_of_not_dvd (by omega)

lemma Ysum (L : ℕ) : ∀ i k, i < 2 ^ L → k + 1 < 2 ^ L →
    ∑ j ∈ range (2 ^ L), tt j (k + 1) * (β (i + j + (k + 1)) (2 * j + k) * β (2 * j + (k + 1)) j) = 0 := by
  induction L with
  | zero => intro i k _ h; simp at h
  | succ L ih =>
    intro i k hi hk
    rw [pow_succ, mul_comm] at hi hk ⊢
    rw [sum_two]
    obtain ⟨i, hi'⟩ := parity i
    obtain ⟨k, rfl | rfl⟩ := parity k
    · -- `k + 1` odd
      have t0 : ∀ j, tt (2 * j) (2 * k + 1) = 1 := by
        intro j; unfold tt
        rw [if_neg]; rintro ⟨h1, h2⟩
        rw [pv_odd, pv_even j (by omega)] at h2; omega
      have t1 : ∀ j, tt (2 * j + 1) (2 * k + 1) = -1 := by
        intro j; unfold tt; rw [if_pos ⟨by omega, by rw [pv_odd, pv_odd]⟩]
      obtain ⟨x, y, z⟩ := ones L i k (by omega) (by omega)
      rcases hi' with rfl | rfl
      · calc _ = A0 (2 ^ L) i k - B1 (2 ^ L) i k := by
              unfold A0 B1; rw [← sum_sub_distrib]
              refine sum_congr rfl fun j _ => ?_
              rw [t0, t1, βe (2 * i + 2 * j + (2 * k + 1)) (2 * (2 * j) + 2 * k) (i + j + k) (2 * j + k) 1 0 (by ring) (by ring) (by simp),
                βe (2 * (2 * j) + (2 * k + 1)) (2 * j) (2 * j + k) j 1 0 (by ring) (by ring) (by simp),
                βe (2 * i + (2 * j + 1) + (2 * k + 1)) (2 * (2 * j + 1) + 2 * k) (i + j + k + 1) (2 * j + k + 1) 0 0 (by ring) (by ring) (by simp),
                βe (2 * (2 * j + 1) + (2 * k + 1)) (2 * j + 1) (2 * j + k + 1) j 1 1 (by ring) (by ring) (by simp)]
              ring
          _ = 0 := by rw [x, z]; rfl
      · calc _ = A1 (2 ^ L) i k - B1 (2 ^ L) i k := by
              unfold A1 B1; rw [← sum_sub_distrib]
              refine sum_congr rfl fun j _ => ?_
              rw [t0, t1, βe (2 * i + 1 + 2 * j + (2 * k + 1)) (2 * (2 * j) + 2 * k) (i + j + k + 1) (2 * j + k) 0 0 (by ring) (by ring) (by simp),
                βe (2 * (2 * j) + (2 * k + 1)) (2 * j) (2 * j + k) j 1 0 (by ring) (by ring) (by simp),
                βe (2 * i + 1 + (2 * j + 1) + (2 * k + 1)) (2 * (2 * j + 1) + 2 * k) (i + j + k + 1) (2 * j + k + 1) 1 0 (by ring) (by ring) (by simp),
                βe (2 * (2 * j + 1) + (2 * k + 1)) (2 * j + 1) (2 * j + k + 1) j 1 1 (by ring) (by ring) (by simp)]
              ring
          _ = 0 := by rw [y, z]; rfl
    · -- `k + 1` even
      have t0 : ∀ j, tt (2 * j) (2 * k + 1 + 1) = tt j (k + 1) := by
        intro j; unfold tt
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pv_even _ (Nat.succ_ne_zero k)]
        rcases Nat.eq_zero_or_pos j with rfl | h
        · simp
        · rw [pv_even j (by omega)]; congr 1; simp
      have t1 : ∀ j, β (2 * (2 * j + 1) + (2 * k + 1 + 1)) (2 * j + 1) = 0 := fun j => βz _ _ (2 * j + 1 + k + 1) j (by ring) (by ring)
      rcases hi' with rfl | rfl
      · refine sum_eq_zero fun j _ => ?_
        rw [t1, βz (2 * i + 2 * j + (2 * k + 1 + 1)) (2 * (2 * j) + (2 * k + 1)) (i + j + k + 1) (2 * j + k) (by ring) (by ring)]; ring
      · rw [← ih i k (by omega) (by omega)]
        refine sum_congr rfl fun j _ => ?_
        rw [t0, t1, βe (2 * i + 1 + 2 * j + (2 * k + 1 + 1)) (2 * (2 * j) + (2 * k + 1)) (i + j + (k + 1)) (2 * j + k) 1 1 (by ring) (by ring) (by simp),
          βe (2 * (2 * j) + (2 * k + 1 + 1)) (2 * j) (2 * j + (k + 1)) j 0 0 (by ring) (by ring) (by simp)]
        ring

lemma u_eq (k j : ℕ) : u (k + 1) j = tt j (k + 1) * β (2 * j + (k + 1)) j := by
  unfold u tt sg
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [β]
  rw [if_neg (by omega)]
  obtain ⟨k, rfl | rfl⟩ := parity k <;> obtain ⟨j, rfl | rfl⟩ := parity j
  · have h1 : ¬ Even (2 * k + 1) := by simp
    rw [if_neg (fun h => h1 h.1), if_neg (by rw [pv_odd, pv_even j (by omega)]; omega)]; simp
  · have h1 : ¬ Even (2 * k + 1) := by simp
    rw [if_neg (fun h => h1 h.1), if_pos ⟨by omega, by rw [pv_odd, pv_odd]⟩]; simp [pow_succ]
  · have h1 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    have : (Even (2 * k + 1 + 1) ∧ padicValNat 2 (2 * j) ≤ padicValNat 2 (2 * k + 1 + 1)) ↔ (2 * j ≠ 0 ∧ padicValNat 2 (2 * j) ≤ padicValNat 2 (2 * k + 1 + 1)) :=
      ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨h1, h.2⟩⟩
    simp only [this]; simp
  · rw [βz (2 * (2 * j + 1) + (2 * k + 1 + 1)) (2 * j + 1) (2 * j + 1 + k + 1) j (by ring) (by ring)]; simp

lemma bz_c (i j k : ℕ) : ((bz (i + j + (k + 1)) ((i : ℤ) - j + 1) % 2 : ℕ) : ℤ) = β (i + j + (k + 1)) (2 * j + k) := by
  unfold bz β
  split_ifs with h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
  · rw [show ((i : ℤ) - j + 1).toNat = i + 1 - j by omega, ← Nat.choose_symm (by omega : i + 1 - j ≤ i + j + (k + 1)),
      show i + j + (k + 1) - (i + 1 - j) = 2 * j + k by omega]

/-- **Theorem 2**: formula (109) with the corrected sign -/
theorem thm2 (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) : (M109 k n).det = sg n k * ((cat k n % 2 : ℕ) : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := hessenberg (fun i j => β (i + j + (k + 1)) (2 * j + k)) (u (k + 1)) (fun i => by
      show β (i + (i + 1) + (k + 1)) (2 * (i + 1) + k) = 1
      rw [show i + (i + 1) + (k + 1) = 2 * (i + 1) + k by ring, β_self])
    (fun i j h => β_lt (by omega)) rfl (fun i => by
      have h1 := Ysum (i + k + 2) i k ((by omega : i < i + k + 2).trans Nat.lt_two_pow_self) ((by omega : k + 1 < i + k + 2).trans Nat.lt_two_pow_self)
      rw [← h1]
      have h2 : i + 2 ≤ 2 ^ (i + k + 2) := le_trans (by omega) (Nat.lt_two_pow_self (n := i + k + 2)).le
      rw [sum_congr rfl fun j _ => show β (i + j + (k + 1)) (2 * j + k) * u (k + 1) j = tt j (k + 1) * (β (i + j + (k + 1)) (2 * j + k) * β (2 * j + (k + 1)) j) by rw [u_eq]; ring]
      refine sum_subset (range_subset_range.2 h2) fun j _ hj => ?_
      rw [mem_range, not_lt] at hj
      rw [β_lt (by omega : i + j + (k + 1) < 2 * j + k)]; ring) n
  have e : M109 (k + 1) n = Matrix.of fun i j : Fin n => β (i + j + (k + 1)) (2 * j + k) := by
    ext i j; simp only [M109, Matrix.of_apply, bz_c]
  rw [e, h, u, if_neg (by omega), cat_mod _ _ hk, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

/-- (109) as printed -/
def Conj109 : Prop := ∀ k n, 1 ≤ k → 1 ≤ n → (M109 k n).det = (-1) ^ (k - 1) * ((cat k n % 2 : ℕ) : ℤ)

/-- it fails for `k = 6`, `n = 4`: the determinant is `1`, the printed formula gives `-1` -/
theorem conj109_false : (M109 6 4).det = 1 ∧ ((cat 6 4 % 2 : ℕ) : ℤ) = 1 ∧ ¬ Conj109 := by
  have h2 : ((cat 6 4 % 2 : ℕ) : ℤ) = 1 := by decide +kernel
  have h1 : (M109 6 4).det = 1 := by
    rw [thm2 6 4 (by norm_num) (by norm_num), h2, sg, if_neg]; · rfl
    rintro ⟨_, h⟩
    have a1 := pv_even 2 (by norm_num); have a2 := pv_even 1 (by norm_num); have a3 := pv_even 3 (by norm_num); have a4 := pv_odd 1
    norm_num at a1 a2 a3 a4 h; omega
  refine ⟨h1, h2, fun h => ?_⟩
  have := h 6 4 (by norm_num) (by norm_num)
  rw [h1, h2] at this; norm_num at this

end Cigler

open Finset

namespace Cigler

/-! ### Conjecture 14 -/

/-- the residue mod 3 in `{-1, 0, 1}` -/
def μ (n : ℤ) : ℤ := ((n : ZMod 3)).valMinAbs

lemma vm (a b : ZMod 3) : (a * b).valMinAbs = a.valMinAbs * b.valMinAbs := by revert a b; decide
lemma μ_mul (a b : ℤ) : μ (a * b) = μ a * μ b := by unfold μ; push_cast; exact vm _ _
lemma μ_neg (a : ℤ) : μ (-a) = - μ a := by
  have : ∀ a : ZMod 3, (-a).valMinAbs = - a.valMinAbs := by decide
  unfold μ; push_cast; exact this _
lemma μ_congr {a b : ℕ} (h : a ≡ b [MOD 3]) : μ a = μ b := by
  unfold μ; congr 1; push_cast; exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h
lemma μ_res (n : ℕ) : 2 * ((n % 3 : ℕ) : ℤ) = 3 * μ n ^ 2 - μ n := by
  have h : ((n : ℕ) : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := by simp
  have h3 : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have h' : (((n : ℕ) : ℤ) : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := by rw [← h]; simp
  unfold μ; rw [h']
  generalize n % 3 = m at h3 ⊢
  interval_cases m <;> decide

/-- `μ (binom n k)` -/
def γ (n k : ℕ) : ℤ := μ (n.choose k : ℕ)

lemma γe {n k m l a b : ℕ} (hn : n = 3 * m + a) (hk : k = 3 * l + b) (ha : a < 3) (hb : b < 3) : γ n k = μ (a.choose b : ℕ) * γ m l := by
  subst hn; subst hk
  unfold γ; rw [← μ_mul, ← Nat.cast_mul]; exact μ_congr (lucas 3 m l ha hb)

lemma μ0 : μ ((0 : ℕ) : ℤ) = 0 := by decide
lemma μ1 : μ ((1 : ℕ) : ℤ) = 1 := by decide
lemma μ2 : μ ((2 : ℕ) : ℤ) = -1 := by decide
lemma μ0' : μ 0 = 0 := by decide
lemma μ1' : μ 1 = 1 := by decide
lemma μ2' : μ 2 = -1 := by decide

/-- Catalan numbers mod 3 -/
lemma cat3 (m : ℕ) : μ (catalan (3 * m)) = γ (2 * m) m ∧ μ (catalan (3 * m + 1)) = γ (2 * m) m ∧ μ (catalan (3 * m + 2)) = - γ (2 * m + 1) m := by
  have h : ∀ n, catalan n + (2 * n).choose (n + 1) = (2 * n).choose n := by
    intro n
    have h1 := succ_mul_catalan_eq_centralBinom n
    rw [Nat.centralBinom] at h1
    have h2 := Nat.choose_succ_right_eq (2 * n) n
    rw [show 2 * n - n = n by omega] at h2
    have : (n + 1) * (catalan n + (2 * n).choose (n + 1)) = (n + 1) * (2 * n).choose n := by linarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) this
  have hz : ∀ n, ((catalan n : ℕ) : ZMod 3) = ((2 * n).choose n : ℕ) - ((2 * n).choose (n + 1) : ℕ) := by
    intro n; rw [← h n]; push_cast; ring
  have L : ∀ {n k m l a b : ℕ} (_ : n = 3 * m + a) (_ : k = 3 * l + b) (_ : a < 3) (_ : b < 3), ((n.choose k : ℕ) : ZMod 3) = (a.choose b : ℕ) * (m.choose l : ℕ) := by
    intro n k m l a b hn hk ha hb
    subst hn; subst hk
    rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (lucas 3 m l ha hb)
  have e : ∀ {n : ℕ} {x : ZMod 3}, ((n : ℕ) : ZMod 3) = x → μ n = x.valMinAbs := by intro n x h; unfold μ; rw [← h]; simp
  refine ⟨?_, ?_, ?_⟩
  · refine (e ((hz _).trans ?_)).trans (e rfl).symm
    rw [L (show 2 * (3 * m) = 3 * (2 * m) + 0 by ring) (show 3 * m = 3 * m + 0 by ring) (by norm_num) (by norm_num),
      L (show 2 * (3 * m) = 3 * (2 * m) + 0 by ring) (show 3 * m + 1 = 3 * m + 1 by ring) (by norm_num) (by norm_num)]
    simp
  · refine (e ((hz _).trans ?_)).trans (e rfl).symm
    rw [L (show 2 * (3 * m + 1) = 3 * (2 * m) + 2 by ring) (show 3 * m + 1 = 3 * m + 1 by ring) (by norm_num) (by norm_num),
      L (show 2 * (3 * m + 1) = 3 * (2 * m) + 2 by ring) (show 3 * m + 1 + 1 = 3 * m + 2 by ring) (by norm_num) (by norm_num)]
    simp; ring
  · have e2 : ∀ x : ZMod 3, (-x).valMinAbs = - x.valMinAbs := by decide
    unfold γ
    rw [e (n := (2 * m + 1).choose m) rfl, ← e2]
    refine e ((hz _).trans ?_)
    rw [L (show 2 * (3 * m + 2) = 3 * (2 * m + 1) + 1 by ring) (show 3 * m + 2 = 3 * m + 2 by ring) (by norm_num) (by norm_num),
      L (show 2 * (3 * m + 2) = 3 * (2 * m + 1) + 1 by ring) (show 3 * m + 2 + 1 = 3 * (m + 1) + 0 by ring) (by norm_num) (by norm_num),
      Nat.choose_symm_of_eq_add (show 2 * m + 1 = m + 1 + m by ring)]
    simp

/-- `W c d e`, `Z c d e`: sums over `m` of `μ(binom(i+m+c, 2m+d))^e (-1)^m` times `μ(binom(2m,m))` or `μ(binom(2m+1,m))` -/
def W (c d e K i : ℕ) : ℤ := ∑ m ∈ range K, γ (i + m + c) (2 * m + d) ^ e * (-1) ^ m * γ (2 * m) m
def Z (c d e K i : ℕ) : ℤ := ∑ m ∈ range K, γ (i + m + c) (2 * m + d) ^ e * (-1) ^ m * γ (2 * m + 1) m

lemma s0 (m : ℕ) : (-1 : ℤ) ^ (3 * m) = (-1) ^ m := by rw [pow_mul]; norm_num
lemma s1 (m : ℕ) : (-1 : ℤ) ^ (3 * m + 1) = - (-1) ^ m := by rw [pow_succ, s0]; ring
lemma s2 (m : ℕ) : (-1 : ℤ) ^ (3 * m + 2) = (-1) ^ m := by rw [pow_add, s0]; ring

lemma w0 (m : ℕ) : γ (2 * (3 * m)) (3 * m) = γ (2 * m) m := by
  rw [γe (m := 2 * m) (l := m) (a := 0) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; simp [μ1']
lemma w1 (m : ℕ) : γ (2 * (3 * m + 1)) (3 * m + 1) = - γ (2 * m) m := by
  rw [γe (m := 2 * m) (l := m) (a := 2) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; simp [μ2']
lemma w2 (m : ℕ) : γ (2 * (3 * m + 2)) (3 * m + 2) = 0 := by
  rw [γe (m := 2 * m + 1) (l := m) (a := 1) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; simp [μ0']
lemma z0 (m : ℕ) : γ (2 * (3 * m) + 1) (3 * m) = γ (2 * m) m := by
  rw [γe (m := 2 * m) (l := m) (a := 1) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; simp [μ1']
lemma z1 (m : ℕ) : γ (2 * (3 * m + 1) + 1) (3 * m + 1) = 0 := by
  rw [γe (m := 2 * m + 1) (l := m) (a := 0) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; simp [μ0']
lemma z2 (m : ℕ) : γ (2 * (3 * m + 2) + 1) (3 * m + 2) = γ (2 * m + 1) m := by
  rw [γe (m := 2 * m + 1) (l := m) (a := 2) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; simp [μ1']

lemma rW001_0 (K i : ℕ) : W 0 0 1 (3 * K) (3 * i) = 1 * W 0 0 1 K i := by
  simp only [W]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 3 * m + 0) (2 * (3 * m) + 0) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 0) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + (3 * m + 1) + 0) (2 * (3 * m + 1) + 0) = 0 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 1) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + (3 * m + 2) + 0) (2 * (3 * m + 2) + 0) = -1 * γ (i + m + 0) (2 * m + 1) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 1) (a := 2) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, w0, w1, w2]
  ring

lemma rW001_1 (K i : ℕ) : W 0 0 1 (3 * K) (3 * i + 1) = 2 * W 0 0 1 K i := by
  simp only [W]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 1 + 3 * m + 0) (2 * (3 * m) + 0) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 1) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 1 + (3 * m + 1) + 0) (2 * (3 * m + 1) + 0) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 2) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 1 + (3 * m + 2) + 0) (2 * (3 * m + 2) + 0) = 0 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 0) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, w0, w1, w2]
  ring

lemma rW001_2 (K i : ℕ) : W 0 0 1 (3 * K) (3 * i + 2) = 1 * W 0 0 1 K i := by
  simp only [W]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 2 + 3 * m + 0) (2 * (3 * m) + 0) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 2) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 2 + (3 * m + 1) + 0) (2 * (3 * m + 1) + 0) = 0 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 0) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 2 + (3 * m + 2) + 0) (2 * (3 * m + 2) + 0) = 1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 1) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, w0, w1, w2]
  ring

lemma rW101_0 (K i : ℕ) : W 1 0 1 (3 * K) (3 * i) = 2 * W 0 0 1 K i := by
  simp only [W]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 3 * m + 1) (2 * (3 * m) + 0) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 1) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + (3 * m + 1) + 1) (2 * (3 * m + 1) + 0) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 2) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + (3 * m + 2) + 1) (2 * (3 * m + 2) + 0) = 0 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 0) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, w0, w1, w2]
  ring

lemma rW101_1 (K i : ℕ) : W 1 0 1 (3 * K) (3 * i + 1) = 1 * W 0 0 1 K i := by
  simp only [W]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 1 + 3 * m + 1) (2 * (3 * m) + 0) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 2) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 1 + (3 * m + 1) + 1) (2 * (3 * m + 1) + 0) = 0 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 0) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 1 + (3 * m + 2) + 1) (2 * (3 * m + 2) + 0) = 1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 1) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, w0, w1, w2]
  ring

lemma rW101_2 (K i : ℕ) : W 1 0 1 (3 * K) (3 * i + 2) = 1 * W 1 0 1 K i := by
  simp only [W]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 2 + 3 * m + 1) (2 * (3 * m) + 0) = 1 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 0) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 2 + (3 * m + 1) + 1) (2 * (3 * m + 1) + 0) = 0 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 1) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 2 + (3 * m + 2) + 1) (2 * (3 * m + 2) + 0) = -1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 2) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, w0, w1, w2]
  ring

lemma rZ111_0 (K i : ℕ) : Z 1 1 1 (3 * K) (3 * i) = 1 * W 0 0 1 K i := by
  simp only [W, Z]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 3 * m + 1) (2 * (3 * m) + 1) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 1) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + (3 * m + 1) + 1) (2 * (3 * m + 1) + 1) = 1 * γ (i + m + 0) (2 * m + 1) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 1) (a := 2) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + (3 * m + 2) + 1) (2 * (3 * m + 2) + 1) = 0 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 0) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, z0, z1, z2]
  ring

lemma rZ111_1 (K i : ℕ) : Z 1 1 1 (3 * K) (3 * i + 1) = (-1) * W 0 0 1 K i := by
  simp only [W, Z]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 1 + 3 * m + 1) (2 * (3 * m) + 1) = -1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 2) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 1 + (3 * m + 1) + 1) (2 * (3 * m + 1) + 1) = 1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 0) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 1 + (3 * m + 2) + 1) (2 * (3 * m + 2) + 1) = 0 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 1) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, z0, z1, z2]
  ring

lemma rZ111_2 (K i : ℕ) : Z 1 1 1 (3 * K) (3 * i + 2) = 1 * Z 1 1 1 K i := by
  simp only [Z]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 2 + 3 * m + 1) (2 * (3 * m) + 1) = 0 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 0) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 2 + (3 * m + 1) + 1) (2 * (3 * m + 1) + 1) = 1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 1) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 2 + (3 * m + 2) + 1) (2 * (3 * m + 2) + 1) = 1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 2) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, z0, z1, z2]
  ring

lemma rW002_0 (K i : ℕ) : W 0 0 2 (3 * K) (3 * i) = 1 * W 0 0 2 K i := by
  simp only [W]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 3 * m + 0) (2 * (3 * m) + 0) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 0) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + (3 * m + 1) + 0) (2 * (3 * m + 1) + 0) = 0 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 1) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + (3 * m + 2) + 0) (2 * (3 * m + 2) + 0) = -1 * γ (i + m + 0) (2 * m + 1) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 1) (a := 2) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, w0, w1, w2]
  ring

lemma rW002_1 (K i : ℕ) : W 0 0 2 (3 * K) (3 * i + 1) = 2 * W 0 0 2 K i := by
  simp only [W]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 1 + 3 * m + 0) (2 * (3 * m) + 0) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 1) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 1 + (3 * m + 1) + 0) (2 * (3 * m + 1) + 0) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 2) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 1 + (3 * m + 2) + 0) (2 * (3 * m + 2) + 0) = 0 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 0) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, w0, w1, w2]
  ring

lemma rW002_2 (K i : ℕ) : W 0 0 2 (3 * K) (3 * i + 2) = 1 * W 0 0 2 K i := by
  simp only [W]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 2 + 3 * m + 0) (2 * (3 * m) + 0) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 2) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 2 + (3 * m + 1) + 0) (2 * (3 * m + 1) + 0) = 0 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 0) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 2 + (3 * m + 2) + 0) (2 * (3 * m + 2) + 0) = 1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 1) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, w0, w1, w2]
  ring

lemma rW102_0 (K i : ℕ) : W 1 0 2 (3 * K) (3 * i) = 2 * W 0 0 2 K i := by
  simp only [W]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 3 * m + 1) (2 * (3 * m) + 0) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 1) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + (3 * m + 1) + 1) (2 * (3 * m + 1) + 0) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 2) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + (3 * m + 2) + 1) (2 * (3 * m + 2) + 0) = 0 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 0) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, w0, w1, w2]
  ring

lemma rW102_1 (K i : ℕ) : W 1 0 2 (3 * K) (3 * i + 1) = 1 * W 0 0 2 K i := by
  simp only [W]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 1 + 3 * m + 1) (2 * (3 * m) + 0) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 2) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 1 + (3 * m + 1) + 1) (2 * (3 * m + 1) + 0) = 0 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 0) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 1 + (3 * m + 2) + 1) (2 * (3 * m + 2) + 0) = 1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 1) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, w0, w1, w2]
  ring

lemma rW102_2 (K i : ℕ) : W 1 0 2 (3 * K) (3 * i + 2) = 1 * W 1 0 2 K i := by
  simp only [W]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 2 + 3 * m + 1) (2 * (3 * m) + 0) = 1 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 0) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 2 + (3 * m + 1) + 1) (2 * (3 * m + 1) + 0) = 0 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 1) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 2 + (3 * m + 2) + 1) (2 * (3 * m + 2) + 0) = -1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 2) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, w0, w1, w2]
  ring

lemma rZ112_0 (K i : ℕ) : Z 1 1 2 (3 * K) (3 * i) = 1 * W 0 0 2 K i := by
  simp only [W, Z]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 3 * m + 1) (2 * (3 * m) + 1) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 1) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + (3 * m + 1) + 1) (2 * (3 * m + 1) + 1) = 1 * γ (i + m + 0) (2 * m + 1) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 1) (a := 2) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + (3 * m + 2) + 1) (2 * (3 * m + 2) + 1) = 0 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 0) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, z0, z1, z2]
  ring

lemma rZ112_1 (K i : ℕ) : Z 1 1 2 (3 * K) (3 * i + 1) = 1 * W 0 0 2 K i := by
  simp only [W, Z]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 1 + 3 * m + 1) (2 * (3 * m) + 1) = -1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 2) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 1 + (3 * m + 1) + 1) (2 * (3 * m + 1) + 1) = 1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 0) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 1 + (3 * m + 2) + 1) (2 * (3 * m + 2) + 1) = 0 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 1) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, z0, z1, z2]
  ring

lemma rZ112_2 (K i : ℕ) : Z 1 1 2 (3 * K) (3 * i + 2) = 1 * Z 1 1 2 K i := by
  simp only [Z]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 2 + 3 * m + 1) (2 * (3 * m) + 1) = 0 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 0) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 2 + (3 * m + 1) + 1) (2 * (3 * m + 1) + 1) = 1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 1) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 2 + (3 * m + 2) + 1) (2 * (3 * m + 2) + 1) = 1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 2) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, z0, z1, z2]
  ring

lemma rC101_0 (K i : ℕ) : ∑ k ∈ range (3 * K), γ (3 * i + k + 1) (2 * k) ^ 1 * (-1) ^ k * μ (catalan k) = 0 := by
  rw [sum_three]
  refine sum_eq_zero fun m _ => ?_
  have e0 : γ (3 * i + 3 * m + 1) (2 * (3 * m)) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 1) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + (3 * m + 1) + 1) (2 * (3 * m + 1)) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 2) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + (3 * m + 2) + 1) (2 * (3 * m + 2)) = 0 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 0) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, (cat3 m).1, (cat3 m).2.1, (cat3 m).2.2]
  ring

lemma rC101_1 (K i : ℕ) : ∑ k ∈ range (3 * K), γ (3 * i + 1 + k + 1) (2 * k) ^ 1 * (-1) ^ k * μ (catalan k) = 1 * W 0 0 1 K i + (-1) * Z 1 1 1 K i := by
  simp only [W, Z]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 1 + 3 * m + 1) (2 * (3 * m)) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 2) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 1 + (3 * m + 1) + 1) (2 * (3 * m + 1)) = 0 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 0) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 1 + (3 * m + 2) + 1) (2 * (3 * m + 2)) = 1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 1) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, (cat3 m).1, (cat3 m).2.1, (cat3 m).2.2]
  ring

lemma rC101_2 (K i : ℕ) : ∑ k ∈ range (3 * K), γ (3 * i + 2 + k + 1) (2 * k) ^ 1 * (-1) ^ k * μ (catalan k) = 1 * W 1 0 1 K i + 1 * Z 1 1 1 K i := by
  simp only [W, Z]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 2 + 3 * m + 1) (2 * (3 * m)) = 1 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 0) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 2 + (3 * m + 1) + 1) (2 * (3 * m + 1)) = 0 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 1) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 2 + (3 * m + 2) + 1) (2 * (3 * m + 2)) = -1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 2) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, (cat3 m).1, (cat3 m).2.1, (cat3 m).2.2]
  ring

lemma rC102_0 (K i : ℕ) : ∑ k ∈ range (3 * K), γ (3 * i + k + 1) (2 * k) ^ 2 * (-1) ^ k * μ (catalan k) = 0 := by
  rw [sum_three]
  refine sum_eq_zero fun m _ => ?_
  have e0 : γ (3 * i + 3 * m + 1) (2 * (3 * m)) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 1) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + (3 * m + 1) + 1) (2 * (3 * m + 1)) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 2) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + (3 * m + 2) + 1) (2 * (3 * m + 2)) = 0 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 0) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, (cat3 m).1, (cat3 m).2.1, (cat3 m).2.2]
  ring

lemma rC102_1 (K i : ℕ) : ∑ k ∈ range (3 * K), γ (3 * i + 1 + k + 1) (2 * k) ^ 2 * (-1) ^ k * μ (catalan k) = 1 * W 0 0 2 K i + (-1) * Z 1 1 2 K i := by
  simp only [W, Z]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 1 + 3 * m + 1) (2 * (3 * m)) = 1 * γ (i + m + 0) (2 * m + 0) := by
    rw [γe (m := i + m + 0) (l := 2 * m + 0) (a := 2) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 1 + (3 * m + 1) + 1) (2 * (3 * m + 1)) = 0 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 0) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 1 + (3 * m + 2) + 1) (2 * (3 * m + 2)) = 1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 1) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, (cat3 m).1, (cat3 m).2.1, (cat3 m).2.2]
  ring

lemma rC102_2 (K i : ℕ) : ∑ k ∈ range (3 * K), γ (3 * i + 2 + k + 1) (2 * k) ^ 2 * (-1) ^ k * μ (catalan k) = 1 * W 1 0 2 K i + (-1) * Z 1 1 2 K i := by
  simp only [W, Z]
  rw [sum_three]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have e0 : γ (3 * i + 2 + 3 * m + 1) (2 * (3 * m)) = 1 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 0) (b := 0) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e1 : γ (3 * i + 2 + (3 * m + 1) + 1) (2 * (3 * m + 1)) = 0 * γ (i + m + 1) (2 * m + 0) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 0) (a := 1) (b := 2) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  have e2 : γ (3 * i + 2 + (3 * m + 2) + 1) (2 * (3 * m + 2)) = -1 * γ (i + m + 1) (2 * m + 1) := by
    rw [γe (m := i + m + 1) (l := 2 * m + 1) (a := 2) (b := 1) (by ring) (by ring) (by norm_num) (by norm_num)]; congr 1
  rw [e0, e1, e2, s0, s1, s2, (cat3 m).1, (cat3 m).2.1, (cat3 m).2.2]
  ring

/-- the relations between the sums -/
lemma rel (L : ℕ) : ∀ i, i < 3 ^ L → W 0 0 1 (2 * 3 ^ L) i = W 0 0 2 (2 * 3 ^ L) i ∧ W 1 0 1 (2 * 3 ^ L) i = W 1 0 2 (2 * 3 ^ L) i ∧
    Z 1 1 1 (2 * 3 ^ L) i = W 1 0 1 (2 * 3 ^ L) i - W 0 0 1 (2 * 3 ^ L) i ∧
    3 * Z 1 1 2 (2 * 3 ^ L) i = W 0 0 1 (2 * 3 ^ L) i + W 1 0 1 (2 * 3 ^ L) i := by
  induction L with
  | zero => intro i hi; obtain rfl : i = 0 := by simpa using hi
            decide +kernel
  | succ L ih =>
    intro i hi
    rw [pow_succ] at hi
    rw [show 2 * 3 ^ (L + 1) = 3 * (2 * 3 ^ L) by ring]
    obtain ⟨j, rfl | rfl | rfl⟩ : ∃ j, i = 3 * j ∨ i = 3 * j + 1 ∨ i = 3 * j + 2 := ⟨i / 3, by omega⟩ <;>
      obtain ⟨x, y, z, w⟩ := ih j (by omega)
    · rw [rW001_0, rW101_0, rZ111_0, rW002_0, rW102_0, rZ112_0]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rw [rW001_1, rW101_1, rZ111_1, rW002_1, rW102_1, rZ112_1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rw [rW001_2, rW101_2, rZ111_2, rW002_2, rW102_2, rZ112_2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma c14 (L i : ℕ) (hi : i < 3 ^ (L + 1)) :
    3 * ∑ k ∈ range (3 * (2 * 3 ^ L)), γ (i + k + 1) (2 * k) ^ 2 * (-1) ^ k * μ (catalan k) =
    ∑ k ∈ range (3 * (2 * 3 ^ L)), γ (i + k + 1) (2 * k) ^ 1 * (-1) ^ k * μ (catalan k) := by
  rw [pow_succ] at hi
  obtain ⟨j, rfl | rfl | rfl⟩ : ∃ j, i = 3 * j ∨ i = 3 * j + 1 ∨ i = 3 * j + 2 := ⟨i / 3, by omega⟩ <;>
    obtain ⟨x, y, z, w⟩ := rel L j (by omega)
  · rw [rC102_0, rC101_0]; ring
  · rw [rC102_1, rC101_1]; linarith
  · rw [rC102_2, rC101_2]; linarith

/-- the matrix of (111) -/
def M111 (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => ((bz (i + j + 1) ((i : ℤ) - j + 1) % 3 : ℕ) : ℤ)

lemma bz_d (i j : ℕ) : bz (i + j + 1) ((i : ℤ) - j + 1) = (i + j + 1).choose (2 * j) := by
  unfold bz
  split_ifs with h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
  · rw [show ((i : ℤ) - j + 1).toNat = i + 1 - j by omega, ← Nat.choose_symm (by omega : i + 1 - j ≤ i + j + 1),
      show i + j + 1 - (i + 1 - j) = 2 * j by omega]

/-- **Conjecture 14** -/
theorem conj14 (n : ℕ) : (M111 n).det = μ (catalan n) := by
  have h := hessenberg (fun i j => (((i + j + 1).choose (2 * j) % 3 : ℕ) : ℤ)) (fun j => (-1) ^ j * μ (catalan j)) (fun i => by
      show (((i + (i + 1) + 1).choose (2 * (i + 1)) % 3 : ℕ) : ℤ) = 1
      rw [show i + (i + 1) + 1 = 2 * (i + 1) by ring, Nat.choose_self]; rfl)
    (fun i j h => by show (((i + j + 1).choose (2 * j) % 3 : ℕ) : ℤ) = 0; rw [Nat.choose_eq_zero_of_lt (by omega)]; rfl) (by simp [μ1']) (fun i => by
      have h1 := c14 i i (lt_trans (Nat.lt_succ_self i) (Nat.lt_pow_self (by norm_num)))
      have h2 : i + 2 ≤ 3 * (2 * 3 ^ i) := by have := Nat.lt_pow_self (n := i) (by norm_num : 1 < 3); omega
      have h3 : ∑ j ∈ range (i + 2), (((i + j + 1).choose (2 * j) % 3 : ℕ) : ℤ) * ((-1) ^ j * μ (catalan j)) =
          ∑ j ∈ range (3 * (2 * 3 ^ i)), (((i + j + 1).choose (2 * j) % 3 : ℕ) : ℤ) * ((-1) ^ j * μ (catalan j)) := by
        refine sum_subset (range_subset_range.2 h2) fun j _ hj => ?_
        rw [mem_range, not_lt] at hj
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [h3]
      have h4 : 2 * ∑ j ∈ range (3 * (2 * 3 ^ i)), (((i + j + 1).choose (2 * j) % 3 : ℕ) : ℤ) * ((-1) ^ j * μ (catalan j)) =
          3 * ∑ k ∈ range (3 * (2 * 3 ^ i)), γ (i + k + 1) (2 * k) ^ 2 * (-1) ^ k * μ (catalan k) -
          ∑ k ∈ range (3 * (2 * 3 ^ i)), γ (i + k + 1) (2 * k) ^ 1 * (-1) ^ k * μ (catalan k) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, μ_res]; unfold γ; ring
      rw [h1, sub_self] at h4; linarith) n
  have e : M111 n = Matrix.of fun i j : Fin n => (((i + j + 1 : ℕ).choose (2 * j) % 3 : ℕ) : ℤ) := by
    ext i j; simp only [M111, Matrix.of_apply, bz_d]
  rw [e, h, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

/-! ### Conjecture 13, second part: (110) -/

lemma rot_val (N : ℕ) (n : ℕ) (x : Fin N) : (((finRotate N) ^ n) x : ℕ) = (x + n) % N := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) x.2
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  induction n with
  | zero => simp [Nat.mod_eq_of_lt x.2]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, ← Nat.add_assoc]
    rw [Fin.val_one', ← Nat.add_mod]

/-- the block swap `Fin (m+n) → Fin (m+n)` -/
def flip' (m n : ℕ) : Equiv.Perm (Fin (m + n)) := finAddFlip.trans (finCongr (Nat.add_comm n m))

lemma sign_flip (m n : ℕ) : Equiv.Perm.sign (flip' m n) = (-1) ^ (m * n) := by
  have e : flip' m n = (finRotate (m + n)) ^ n := by
    ext x
    rw [rot_val]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) x
    · simp only [flip', Equiv.trans_apply, finAddFlip_apply_castAdd, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]
      rw [Nat.mod_eq_of_lt (by have := k.2; omega)]; ring
    · simp only [flip', Equiv.trans_apply, finAddFlip_apply_natAdd, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]
      rw [show m + (k : ℕ) + n = k + (m + n) by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := k.2; omega)]
  rw [e, map_pow, sign_finRotate, ← pow_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [show m + (n + 1) - 1 = m + n by omega, show (m + n) * (n + 1) = m * (n + 1) + n * (n + 1) by ring, pow_add,
      Even.neg_one_pow (Nat.even_mul_succ_self n), mul_one]

lemma detM12 (N : ℕ) : (M12 N).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · refine prod_eq_one fun i _ => ?_
    simp only [M12, Matrix.of_apply, bz_b]
    rw [← two_mul, β_self, pow_mul]; simp
  · intro i j hij
    have : (i : ℕ) < j := hij
    simp only [M12, Matrix.of_apply, bz_b]
    rw [β_lt (by omega)]; simp

/-- Jacobi's complementary minor identity in the shape needed here -/
lemma jacobi (m n : ℕ) (A B : Matrix (Fin (m + n)) (Fin (m + n)) ℤ) (h : A * B = 1) (hd : A.det = 1) :
    (Matrix.of fun i j : Fin n => A (Fin.natAdd m i) (Fin.cast (Nat.add_comm n m) (Fin.castAdd m j))).det =
      (-1) ^ (m * n) * (Matrix.of fun i j : Fin m => B (Fin.cast (Nat.add_comm n m) (Fin.natAdd n i)) (Fin.castAdd n j)).det := by
  set ρ : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv with hρ
  set κ : Fin n ⊕ Fin m ≃ Fin (m + n) := finSumFinEquiv.trans (finCongr (Nat.add_comm n m)) with hκ
  set A' := A.submatrix ρ κ with hA'
  set B' := B.submatrix κ ρ with hB'
  have h1 : A' * B' = 1 := by rw [hA', hB', Matrix.submatrix_mul_equiv, h]; simp
  set Y : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℤ := Matrix.fromBlocks 1 B'.toBlocks₁₁ 0 B'.toBlocks₂₁ with hY
  -- `A' * (e | first block of B')`
  have h2 : A' * Y = Matrix.fromBlocks A'.toBlocks₁₁ 1 A'.toBlocks₂₁ 0 := by
    have e1 := Matrix.fromBlocks_toBlocks A'
    have e2 := Matrix.fromBlocks_toBlocks B'
    rw [← e1, ← e2, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at h1
    conv_lhs => rw [← e1, hY]
    rw [Matrix.fromBlocks_multiply, h1.1, h1.2.2.1]; simp
  set Z : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℤ := Matrix.fromBlocks 1 A'.toBlocks₁₁ 0 A'.toBlocks₂₁ with hZ
  have h3 : A' * Y = Z.submatrix id (Equiv.sumComm (Fin n) (Fin m)) := by
    rw [h2, hZ]; ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  have dY : Y.det = B'.toBlocks₂₁.det := by rw [hY, Matrix.det_fromBlocks_zero₂₁]; simp
  have dZ : Z.det = A'.toBlocks₂₁.det := by rw [hZ, Matrix.det_fromBlocks_zero₂₁]; simp
  -- transport everything to `Fin (m+n)`
  have h4 : A * Y.submatrix κ.symm κ.symm = (Z.submatrix ρ.symm ρ.symm).submatrix id (ρ.symm.trans ((Equiv.sumComm (Fin m) (Fin n)).trans κ)).symm := by
    have h5 := congrArg (fun M : Matrix (Fin m ⊕ Fin n) (Fin n ⊕ Fin m) ℤ => M.submatrix ρ.symm κ.symm) h3
    rw [← Matrix.submatrix_mul_equiv A' Y ρ.symm κ.symm κ.symm] at h5
    have e : A'.submatrix ρ.symm κ.symm = A := by ext; simp [hA']
    rw [e] at h5
    rw [h5]; ext i j; simp
  have h6 : (ρ.symm.trans ((Equiv.sumComm (Fin m) (Fin n)).trans κ)) = flip' m n := by
    ext x; simp [hρ, hκ, flip', finAddFlip]
  rw [h6] at h4
  have h7 := congrArg Matrix.det h4
  rw [Matrix.det_mul, hd, one_mul, Matrix.det_submatrix_equiv_self, Matrix.det_permute', Matrix.det_submatrix_equiv_self, dY, dZ,
    Equiv.Perm.sign_symm, sign_flip] at h7
  have e1 : A'.toBlocks₂₁ = Matrix.of fun i j : Fin n => A (Fin.natAdd m i) (Fin.cast (Nat.add_comm n m) (Fin.castAdd m j)) := by
    ext i j; simp [hA', hρ, hκ, Matrix.toBlocks₂₁]
  have e2 : B'.toBlocks₂₁ = Matrix.of fun i j : Fin m => B (Fin.cast (Nat.add_comm n m) (Fin.natAdd n i)) (Fin.castAdd n j) := by
    ext i j; simp [hB', hρ, hκ, Matrix.toBlocks₂₁]
  rw [← e1, ← e2, h7]
  push_cast
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

/-- **Equation (110)** -/
theorem eq110 (m n : ℕ) : (Matrix.of fun i j : Fin n => ((bz (i + j + m) ((i : ℤ) - j + m) % 2 : ℕ) : ℤ)).det =
    (Matrix.of fun i j : Fin m => ((catz (2 * j + 1) ((n : ℤ) + i - j) % 2 : ℕ) : ℤ)).det := by
  have h := jacobi m n (M12 (m + n)) (I12 (m + n)) (conj12 _).1 (detM12 _)
  have e1 : (Matrix.of fun i j : Fin m => (I12 (m + n)) (Fin.cast (Nat.add_comm n m) (Fin.natAdd n i)) (Fin.castAdd n j)) =
      Matrix.of fun i j : Fin m => ((catz (2 * j + 1) ((n : ℤ) + i - j) % 2 : ℕ) : ℤ) := by
    ext i j; simp only [I12, Matrix.of_apply, Fin.val_natAdd, Fin.val_cast, Fin.val_castAdd]; push_cast; rfl
  have e2 : (Matrix.of fun i j : Fin n => (M12 (m + n)) (Fin.natAdd m i) (Fin.cast (Nat.add_comm n m) (Fin.castAdd m j))) =
      Matrix.of fun i j : Fin n => (-1) ^ (m + (i : ℕ)) * (Matrix.of fun i j : Fin n => (-1) ^ (j : ℕ) * ((bz (i + j + m) ((i : ℤ) - j + m) % 2 : ℕ) : ℤ)) i j := by
    ext i j
    simp only [M12, Matrix.of_apply, Fin.val_natAdd, Fin.val_cast, Fin.val_castAdd]
    rw [show m + (i : ℕ) + j = i + j + m by ring, show (((m + i : ℕ) : ℤ) - j) = (i : ℤ) - j + m by push_cast; ring, show (i : ℕ) + j + m = m + i + j by ring, pow_add]; ring
  have e4 : (Matrix.of fun i j : Fin n => (-1 : ℤ) ^ (j : ℕ) * ((bz (i + j + m) ((i : ℤ) - j + m) % 2 : ℕ) : ℤ)) =
      Matrix.of fun i j : Fin n => (-1 : ℤ) ^ (j : ℕ) * (Matrix.of fun i j : Fin n => ((bz (i + j + m) ((i : ℤ) - j + m) % 2 : ℕ) : ℤ)) i j := rfl
  rw [e1, e2, Matrix.det_mul_column, e4, Matrix.det_mul_row, ← mul_assoc, ← prod_mul_distrib] at h
  have e3 : ∏ i : Fin n, (-1 : ℤ) ^ (m + (i : ℕ)) * (-1) ^ (i : ℕ) = (-1) ^ (m * n) := by
    have : ∀ i : Fin n, (-1 : ℤ) ^ (m + (i : ℕ)) * (-1) ^ (i : ℕ) = (-1) ^ m := fun i => by
      rw [← pow_add, add_assoc, ← two_mul, pow_add, pow_mul]; simp
    rw [prod_congr rfl fun i _ => this i]
    simp [pow_mul]
  rw [e3] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h

end Cigler

#print axioms Cigler.conj12
#print axioms Cigler.thm2
#print axioms Cigler.conj109_false
#print axioms Cigler.eq110
#print axioms Cigler.conj14
