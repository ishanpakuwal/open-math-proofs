import Mathlib
open Polynomial

namespace KW

variable (K : Type) [Field K] (p ρ : ℕ) [hp : Fact p.Prime] [CharP K p]

abbrev R := Polynomial K
abbrev A := Polynomial (R K)

noncomputable def Yc : A K := C (X : R K)

noncomputable def g : A K := X * (X - Yc K) ^ (p ^ ρ - 1)

noncomputable def h : ℕ → A K
  | 0 => X
  | i + 1 => (h i).comp (g K p ρ)

noncomputable def c : ℕ → ℕ → R K
  | 0, k => if k = 0 then 1 else 0
  | i + 1, k => (if k = 0 then 0 else c i (k - 1)) + (X : R K) ^ (p ^ ρ) ^ k * c i k

noncomputable def Φ (i : ℕ) : A K :=
  ∑ k ∈ Finset.range (i + 1), C (c K p ρ i k) * X ^ ((p ^ ρ) ^ k)

lemma c_eq_zero (i k : ℕ) (hk : i < k) : c K p ρ i k = 0 := by
  induction i generalizing k with
  | zero => simp [c]; omega
  | succ i ih =>
    simp only [c]
    rw [ih k (by omega), ih (k-1) (by omega)]; simp

lemma frob (x y : A K) (k : ℕ) :
    (x + y) ^ ((p ^ ρ) ^ k) = x ^ ((p ^ ρ) ^ k) + y ^ ((p ^ ρ) ^ k) := by
  rw [← pow_mul]; exact add_pow_char_pow x y p (ρ * k)

noncomputable def φ : A K := X ^ (p ^ ρ) + Yc K * X

lemma Φ_succ (i : ℕ) : Φ K p ρ (i + 1) =
    ∑ k ∈ Finset.range (i + 1), C (c K p ρ i k) * X ^ ((p ^ ρ) ^ (k + 1)) +
    ∑ k ∈ Finset.range (i + 1), C ((X : R K) ^ (p ^ ρ) ^ k * c K p ρ i k) * X ^ ((p ^ ρ) ^ k) := by
  have hc : ∀ k, c K p ρ (i+1) k = (if k = 0 then 0 else c K p ρ i (k - 1)) + (X : R K) ^ (p ^ ρ) ^ k * c K p ρ i k :=
    fun k => rfl
  unfold Φ
  simp only [hc, C_add, add_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_range_succ']; simp
  · rw [Finset.sum_range_succ, c_eq_zero K p ρ i (i+1) (by omega)]; simp

lemma Φ_comp (i : ℕ) : (Φ K p ρ i).comp (φ K p ρ) = Φ K p ρ (i + 1) := by
  have key : ∀ k, (X ^ p ^ ρ + Yc K * X : A K) ^ ((p ^ ρ) ^ k)
      = X ^ ((p ^ ρ) ^ (k+1)) + C ((X : R K) ^ (p ^ ρ) ^ k) * X ^ ((p ^ ρ) ^ k) := by
    intro k; rw [frob, mul_pow, ← pow_mul, pow_succ', Yc, ← C_pow]
  rw [Φ_succ]; unfold Φ
  simp only [sum_comp, mul_comp, C_comp, X_pow_comp, φ, key, mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl (fun k _ => ?_))
  rw [C_mul]; ring

variable {p} in
lemma n_even (hp2 : p ≠ 2) : Even (p ^ ρ - 1) := by
  have ho : Odd (p ^ ρ) := (hp.out.odd_of_ne_two hp2).pow
  rcases ho with ⟨m, hm⟩; exact ⟨m, by omega⟩

lemma q_ge (hρ : 1 ≤ ρ) : 2 ≤ p ^ ρ :=
  le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)

/-- `T = -θ^(q-1)` -/
noncomputable def T : A K := -X ^ (p ^ ρ - 1)

lemma g_comp_T (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) :
    (g K p ρ).comp (T K p ρ) = -(φ K p ρ) ^ (p ^ ρ - 1) := by
  have hq := q_ge p ρ hρ
  set n := p ^ ρ - 1 with hn
  have hqn : p ^ ρ = n + 1 := by omega
  have he : Even n := n_even ρ hp2
  simp only [g, T, mul_comp, X_comp, pow_comp, sub_comp, Yc, C_comp, φ]
  rw [← hn, hqn]
  have : (-X ^ n - C X : A K) = -(X ^ n + C X) := by ring
  rw [this, show (-(X ^ n + C X) : A K) ^ n = (X ^ n + C X) ^ n from he.neg_pow (X ^ n + C X : A K)]
  have : (X ^ (n + 1) + C X * X : A K) = X * (X ^ n + C X) := by ring
  rw [this, mul_pow]; ring

lemma T_comp_φ : (T K p ρ).comp (φ K p ρ) = -(φ K p ρ) ^ (p ^ ρ - 1) := by
  simp [T]

lemma c_zero_zero : c K p ρ 0 0 = 1 := by simp [c]

lemma h_comp_T (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) (i : ℕ) :
    (h K p ρ i).comp (T K p ρ) = -(Φ K p ρ i) ^ (p ^ ρ - 1) := by
  induction i with
  | zero => simp [h, Φ, c_zero_zero, T]
  | succ i ih =>
    simp only [h]
    rw [comp_assoc, g_comp_T K p ρ hp2 hρ, ← T_comp_φ, ← comp_assoc, ih, ← Φ_comp]
    simp

/-- `e k = 1 + q + ... + q^(k-1)` -/
def e : ℕ → ℕ
  | 0 => 0
  | k + 1 => p ^ ρ * e k + 1

lemma e_spec (hρ : 1 ≤ ρ) (k : ℕ) : (p ^ ρ - 1) * e p ρ k + 1 = (p ^ ρ) ^ k := by
  have hq := q_ge p ρ hρ
  induction k with
  | zero => simp [e]
  | succ k ih =>
    simp only [e, pow_succ]
    have : (p ^ ρ - 1) * (p ^ ρ * e p ρ k + 1) + 1 = p ^ ρ * ((p ^ ρ - 1) * e p ρ k + 1) := by
      zify [show 1 ≤ p ^ ρ by omega]; ring
    rw [this, ih]; ring

noncomputable def a (i k : ℕ) : R K := (-1) ^ (e p ρ k) * c K p ρ i k

noncomputable def P (b : ℕ → R K) (r : ℕ) : A K :=
  ∑ k ∈ Finset.range (r + 1), C (b k) * X ^ (e p ρ k)

noncomputable def S (i : ℕ) : A K := P K p ρ (a K p ρ i) i

lemma S_comp_T (hρ : 1 ≤ ρ) (i : ℕ) : X * (S K p ρ i).comp (T K p ρ) = Φ K p ρ i := by
  simp only [S, P, Φ, sum_comp, mul_comp, C_comp, X_pow_comp, T, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (-X ^ (p ^ ρ - 1) : A K) ^ e p ρ k = (-1) ^ e p ρ k * (X ^ (p ^ ρ - 1)) ^ e p ρ k from neg_pow (X ^ (p ^ ρ - 1) : A K) (e p ρ k), ← pow_mul, a, C_mul, ← e_spec p ρ hρ k, pow_succ]
  have h1 : ((-1 : R K) ^ e p ρ k) * (-1) ^ e p ρ k = 1 := by
    rw [← mul_pow]; simp
  have : C ((-1 : R K) ^ e p ρ k) * ((-1 : A K) ^ e p ρ k) = 1 := by
    rw [show ((-1 : A K) ^ e p ρ k) = C ((-1 : R K) ^ e p ρ k) by simp, ← C_mul, h1, C_1]
  calc X * (C ((-1) ^ e p ρ k) * C (c K p ρ i k) * ((-1) ^ e p ρ k * X ^ ((p ^ ρ - 1) * e p ρ k)))
      = (C ((-1 : R K) ^ e p ρ k) * ((-1 : A K) ^ e p ρ k)) * (C (c K p ρ i k) * (X ^ ((p ^ ρ - 1) * e p ρ k) * X)) := by ring
    _ = _ := by rw [this, one_mul]

theorem h_closed (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) (i : ℕ) :
    h K p ρ i = X * (S K p ρ i) ^ (p ^ ρ - 1) := by
  have hq := q_ge p ρ hρ
  have h1 : (h K p ρ i - X * (S K p ρ i) ^ (p ^ ρ - 1)).comp (T K p ρ) = 0 := by
    rw [sub_comp, h_comp_T K p ρ hp2 hρ, ← S_comp_T K p ρ hρ, mul_comp, X_comp, pow_comp, mul_pow]
    simp only [T]; ring
  rcases comp_eq_zero_iff.mp h1 with h2 | ⟨_, h3⟩
  · exact sub_eq_zero.mp h2
  · exfalso
    have : (T K p ρ).natDegree = p ^ ρ - 1 := by simp [T]
    rw [h3, natDegree_C] at this; omega

end KW
