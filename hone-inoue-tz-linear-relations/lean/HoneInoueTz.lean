import Mathlib

open Finset

/-- An orbit of the Hone–Inoue `T_z`-system for the affine quiver `Ã_{1,N-1}`, `N = q + 2`:
`x (n+N) x n = Z n (x (n+N-1) x (n+1) + 1)`, `Z (n+N-2) Z n = 1`, in a field, never zero. -/
structure TZ (K : Type*) [Field K] (q : ℕ) where
  x : ℤ → K
  Z : ℤ → K
  hrec : ∀ n : ℤ, x (n + q + 2) * x n = Z n * (x (n + q + 1) * x (n + 1) + 1)
  zper : ∀ n : ℤ, Z (n + q) * Z n = 1
  nx : ∀ n, x n ≠ 0

namespace TZ
variable {K : Type*} [Field K] {q : ℕ} (T : TZ K q)

theorem nZ (n : ℤ) : T.Z n ≠ 0 := by
  intro h; have := T.zper n; rw [h, mul_zero] at this; exact zero_ne_one this

/-- The step-1 coefficient: `x (n+2) + x n / Z n = J n * x (n+1)`. -/
noncomputable def J (n : ℤ) : K := (T.x (n + 2) * T.Z n + T.x n) / (T.Z n * T.x (n + 1))

theorem J_rel (n : ℤ) : T.x (n + 2) = T.J n * T.x (n + 1) - T.x n / T.Z n := by
  unfold J; field_simp [T.nZ n, T.nx (n+1)]; ring

theorem zshift (m : ℤ) : T.Z (m + q + 1) = (T.Z (m + 1))⁻¹ := by
  have h := T.zper (m + 1)
  rw [show m + 1 + (q : ℤ) = m + q + 1 by ring] at h
  exact eq_inv_of_mul_eq_one_left h

/-- Twisted periodicity: `J (n+N-1) = Z (n+1) J n`. -/
theorem twist (n : ℤ) : T.J (n + q + 1) = T.Z (n + 1) * T.J n := by
  have r0 := T.hrec n
  have r1 := T.hrec (n + 1)
  have hz := T.zshift n
  rw [show n + 1 + (q : ℤ) + 2 = n + q + 3 by ring, show n + 1 + (q : ℤ) + 1 = n + q + 2 by ring,
    show n + 1 + 1 = n + 2 by ring] at r1
  unfold J
  rw [show n + (q : ℤ) + 1 + 2 = n + q + 3 by ring, show n + (q : ℤ) + 1 + 1 = n + q + 2 by ring, hz]
  have := T.nZ n; have := T.nZ (n+1); have := T.nx (n+1); have := T.nx (n + q + 2)
  field_simp
  linear_combination (T.Z n) * r1 - (T.Z (n+1)) * r0

/-- `W m j = Z (m+j)^{(-1)^j}`. -/
noncomputable def W (m : ℤ) (j : ℕ) : K := if Even j then T.Z (m + j) else (T.Z (m + j))⁻¹

theorem W_succ (m : ℤ) (j : ℕ) : T.W m (j + 1) = (T.W (m + 1) j)⁻¹ := by
  unfold W
  rw [show m + ((j + 1 : ℕ) : ℤ) = m + 1 + j by push_cast; ring]
  by_cases h : Even j
  · rw [if_neg (by rw [Nat.even_add_one]; exact not_not.mpr h), if_pos h]
  · rw [if_pos (by rw [Nat.even_add_one]; exact h), if_neg h, inv_inv]

theorem Zk (m : ℤ) (k : ℕ) : T.Z (m + k * (q + 1)) = T.W m k := by
  induction k generalizing m with
  | zero => simp [W]
  | succ k ih =>
    rw [T.W_succ, ← ih (m + 1), show m + 1 + (k : ℤ) * (q + 1) = (m + k * (q + 1)) + 1 by ring,
      ← T.zshift]
    congr 1; push_cast; ring

/-- `J (n + k (q+1)) = (∏_{j<k} W (n+1) j) J n`. -/
theorem Jk (n : ℤ) (k : ℕ) : T.J (n + k * (q + 1)) = (∏ j ∈ range k, T.W (n + 1) j) * T.J n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, show n + ((k + 1 : ℕ) : ℤ) * (q + 1) = n + k * (q + 1) + q + 1 by
      push_cast; ring, T.twist, ih, ← T.Zk]
    rw [show n + k * (q + 1) + 1 = n + 1 + k * (q + 1) by ring]; ring

theorem Z2q (n : ℤ) : T.Z (n + 2 * q) = T.Z n := by
  have h1 := T.zper n
  have h2 := T.zper (n + q)
  rw [show n + (q : ℤ) + q = n + 2 * q by ring] at h2
  have := T.nZ (n + q)
  have : T.Z (n + 2 * q) * T.Z (n + q) = T.Z n * T.Z (n + q) := by rw [h2, mul_comm, h1]
  exact mul_right_cancel₀ (T.nZ (n + q)) this

theorem Zper (n : ℤ) (m : ℕ) : T.Z (n + m * (2 * q)) = T.Z n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n + ((m + 1 : ℕ) : ℤ) * (2 * q) = n + m * (2 * q) + 2 * q by push_cast; ring, T.Z2q, ih]

theorem prod_block (n : ℤ) : ∏ j ∈ range (2 * q), T.Z (n + j) = 1 := by
  rw [two_mul, prod_range_add, ← prod_mul_distrib]
  apply prod_eq_one; intro j _
  have := T.zper (n + j)
  rw [show n + ((q + j : ℕ) : ℤ) = n + j + q by push_cast; ring]
  rw [mul_comm]; simpa [mul_comm] using this

theorem prod_blocks (n : ℤ) (m : ℕ) : ∏ j ∈ range (m * (2 * q)), T.Z (n + j) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * (2 * q) = m * (2 * q) + 2 * q by ring, prod_range_add, ih, one_mul]
    have := T.prod_block (n + (m * (2 * q) : ℕ))
    simpa [add_assoc] using this

end TZ

open Finset Matrix

namespace TZ
variable {K : Type*} [Field K] {q : ℕ} (T : TZ K q)

/-- Transfer matrix: `(x (n+2), x (n+1)) = Tm n (x (n+1), x n)`. -/
noncomputable def Tm (n : ℤ) : Matrix (Fin 2) (Fin 2) K := !![T.J n, -(T.Z n)⁻¹; 1, 0]
noncomputable def Ti (n : ℤ) : Matrix (Fin 2) (Fin 2) K := !![0, 1; -(T.Z n), T.Z n * T.J n]
def X (n : ℤ) : Fin 2 → K := ![T.x (n + 1), T.x n]

theorem Tm_Ti (n : ℤ) : T.Tm n * T.Ti n = 1 := by
  have := T.nZ n
  ext i j; fin_cases i <;> fin_cases j <;> simp [Tm, Ti, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals (try field_simp)
  all_goals (try ring)
theorem Ti_Tm (n : ℤ) : T.Ti n * T.Tm n = 1 := by
  have := T.nZ n
  ext i j; fin_cases i <;> fin_cases j <;> simp [Tm, Ti, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals (try field_simp)
  all_goals (try ring)

theorem X_succ (n : ℤ) : T.X (n + 1) = T.Tm n *ᵥ T.X n := by
  have h := T.J_rel n
  ext i; fin_cases i
  · simp [X, Tm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [show n + 1 + 1 = n + 2 by ring, h]; ring
  · simp [X, Tm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Ordered product `Tm (n+k-1) ⋯ Tm n`. -/
noncomputable def P (n : ℤ) : ℕ → Matrix (Fin 2) (Fin 2) K
  | 0 => 1
  | k + 1 => T.Tm (n + k) * P n k

theorem X_add (n : ℤ) (k : ℕ) : T.X (n + k) = T.P n k *ᵥ T.X n := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [show n + ((k + 1 : ℕ) : ℤ) = n + k + 1 by push_cast; ring, T.X_succ, ih, P,
      Matrix.mulVec_mulVec]

theorem P_succ' (n : ℤ) (k : ℕ) : T.P n (k + 1) = T.P (n + 1) k * T.Tm n := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P, ih, P, ← mul_assoc]
    congr 2; push_cast; ring

theorem det_Tm (n : ℤ) : (T.Tm n).det = (T.Z n)⁻¹ := by
  simp [Tm, Matrix.det_fin_two]

theorem det_P (n : ℤ) (k : ℕ) : (T.P n k).det = (∏ j ∈ range k, T.Z (n + j))⁻¹ := by
  induction k with
  | zero => simp [P]
  | succ k ih => rw [P, Matrix.det_mul, ih, det_Tm, prod_range_succ, mul_inv]; ring

theorem cayley (B : Matrix (Fin 2) (Fin 2) K) :
    B * B = B.trace • B - B.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-! ## The gauge argument -/

section gauge
variable (u : ℤ → K) (L : ℕ)

def D (n : ℤ) : Matrix (Fin 2) (Fin 2) K := !![u (n + 1), 0; 0, u n]
noncomputable def E (n : ℤ) : Matrix (Fin 2) (Fin 2) K := !![(u (n + 1))⁻¹, 0; 0, (u n)⁻¹]

variable {u}
variable (hu0 : ∀ n, u n ≠ 0)
include hu0

theorem D_E (n : ℤ) : D u n * E u n = 1 := by
  have := hu0 n; have := hu0 (n + 1)
  ext i j; fin_cases i <;> fin_cases j <;> simp [D, E, Matrix.mul_apply, Fin.sum_univ_two, *]
theorem E_D (n : ℤ) : E u n * D u n = 1 := by
  have := hu0 n; have := hu0 (n + 1)
  ext i j; fin_cases i <;> fin_cases j <;> simp [D, E, Matrix.mul_apply, Fin.sum_univ_two, *]

variable {L}
variable (hJ : ∀ n, T.J (n + L) * u (n + 1) = u (n + 2) * T.J n)
  (hZ : ∀ n, T.Z (n + L) = T.Z n) (hu2 : ∀ n, u (n + 2) = u n)
include hJ hZ hu2

theorem Tm_gauge (n : ℤ) : T.Tm (n + L) = D u (n + 1) * T.Tm n * E u n := by
  have h1 := hu0 (n + 1); have h0 := hu0 n
  have hj := hJ n
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Tm, D, E, Matrix.mul_apply, Fin.sum_univ_two, hZ]
  · rw [show n + 1 + 1 = n + 2 by ring]; field_simp; linear_combination hj
  · rw [show n + 1 + 1 = n + 2 by ring, hu2]; field_simp
  · field_simp

theorem P_gauge (n : ℤ) (k : ℕ) : T.P (n + L) k = D u (n + k) * T.P n k * E u n := by
  induction k with
  | zero => simp [P, D_E hu0]
  | succ k ih =>
    rw [P, P, ih, show n + (L : ℤ) + k = n + k + L by ring, T.Tm_gauge hu0 hJ hZ hu2]
    have := D_E hu0 (n + k)
    rw [show n + ((k + 1 : ℕ) : ℤ) = n + k + 1 by push_cast; ring]
    calc D u (n + ↑k + 1) * T.Tm (n + ↑k) * E u (n + ↑k) * (D u (n + ↑k) * T.P n k * E u n)
        = D u (n + ↑k + 1) * T.Tm (n + ↑k) * (E u (n + ↑k) * D u (n + ↑k)) * T.P n k * E u n := by
          simp only [mul_assoc]
      _ = _ := by rw [E_D hu0]; simp only [mul_one, mul_assoc]

/-- The gauged monodromy. -/
noncomputable def B (n : ℤ) : Matrix (Fin 2) (Fin 2) K := E u n * T.P n L

theorem B_conj (n : ℤ) : T.B (u := u) (L := L) (n + 1) * T.Tm n = T.Tm n * T.B (u := u) (L := L) n := by
  unfold B
  rw [mul_assoc, ← P_succ', P, show n + (L : ℤ) = n + L by rfl, T.Tm_gauge hu0 hJ hZ hu2]
  simp only [← mul_assoc]
  rw [E_D hu0, one_mul]

theorem trB_succ (n : ℤ) : (T.B (u := u) (L := L) (n + 1)).trace = (T.B (u := u) (L := L) n).trace := by
  have h := T.B_conj hu0 hJ hZ hu2 n
  calc (T.B (u := u) (L := L) (n + 1)).trace
      = (T.B (u := u) (L := L) (n + 1) * T.Tm n * T.Ti n).trace := by
        rw [mul_assoc, Tm_Ti, mul_one]
    _ = (T.Tm n * (T.B (u := u) (L := L) n * T.Ti n)).trace := by rw [h, mul_assoc]
    _ = (T.B (u := u) (L := L) n * T.Ti n * T.Tm n).trace := by rw [Matrix.trace_mul_comm, mul_assoc]
    _ = _ := by rw [mul_assoc, Ti_Tm, mul_one]

theorem trB_const (n : ℤ) : (T.B (u := u) (L := L) n).trace = (T.B (u := u) (L := L) 0).trace := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [T.trB_succ hu0 hJ hZ hu2, ih]
  | pred k ih =>
    have := T.trB_succ hu0 hJ hZ hu2 (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -k by ring] at this
    rw [← this, ih]

variable (huL : ∀ n, u (n + L) = u n)
include huL

/-- The key relation: `u n⁻² x (n+2L) - t u n⁻¹ x (n+L) + det B · x n = 0`. -/
theorem gauge_rel (n : ℤ) :
    (u n)⁻¹ * (u n)⁻¹ * T.x (n + 2 * L) - (T.B (u := u) (L := L) n).trace * (u n)⁻¹ * T.x (n + L)
      + (T.B (u := u) (L := L) n).det * T.x n = 0 := by
  have hX1 := T.X_add n L
  have hX2 := T.X_add (n + L) L
  rw [T.P_gauge hu0 hJ hZ hu2, show n + (L : ℤ) = n + L by rfl,
    show D u (n + L) = D u n by simp [D, huL, show n + (L : ℤ) + 1 = n + 1 + L by ring]] at hX2
  have hCH := cayley (T.B (u := u) (L := L) n)
  -- E² X(n+2L) = B² X n,  E X(n+L) = B X n
  have e2 : E u n *ᵥ (E u n *ᵥ T.X (n + L + L)) = (T.B (u := u) (L := L) n * T.B (u := u) (L := L) n) *ᵥ T.X n := by
    rw [hX2, hX1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    unfold B
    congr 1
    simp only [← mul_assoc]; rw [mul_assoc (E u n) (E u n) (D u n), E_D hu0, mul_one]
  have e1 : E u n *ᵥ T.X (n + L) = T.B (u := u) (L := L) n *ᵥ T.X n := by
    rw [hX1, Matrix.mulVec_mulVec]; rfl
  rw [hCH] at e2
  have c := congrFun e2 1
  have c1 := congrFun e1 1
  simp [X, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_mulVec, Matrix.smul_mulVec] at c c1
  rw [show n + (L : ℤ) + L = n + 2 * L by ring] at c
  linear_combination c - (T.B (u := u) (L := L) n).trace * c1

end gauge

end TZ

open Finset Matrix

namespace TZ
variable {K : Type*} [Field K] {q : ℕ} (T : TZ K q)

theorem W_ne (m : ℤ) (j : ℕ) : T.W m j ≠ 0 := by
  unfold W; split_ifs
  · exact T.nZ _
  · exact inv_ne_zero (T.nZ _)

theorem W_add_q (hq : Even q) (m : ℤ) (j : ℕ) : T.W m (q + j) = (T.W m j)⁻¹ := by
  have hz := T.zper (m + j)
  have h' : T.Z (m + ((q + j : ℕ) : ℤ)) = (T.Z (m + j))⁻¹ := by
    rw [show m + ((q + j : ℕ) : ℤ) = m + j + q by push_cast; ring]
    exact eq_inv_of_mul_eq_one_left hz
  unfold W
  by_cases h : Even j
  · rw [if_pos (hq.add h), if_pos h, h']
  · rw [if_neg (by rwa [Nat.even_add, iff_true_intro hq, true_iff]), if_neg h, h', inv_inv]

/-! ## N even (q even) -/

theorem even_case (hq : Even q) :
    ∃ C : K, ∀ n : ℤ, T.x (n + 4 * ((q + 1) * q)) - C * T.x (n + 2 * ((q + 1) * q)) + T.x n = 0 := by
  set L : ℕ := 2 * q * (q + 1) with hL
  have hJ : ∀ n, T.J (n + L) * (fun _ => (1 : K)) (n + 1) = (fun _ => (1 : K)) (n + 2) * T.J n := by
    intro n
    have h := T.Jk n (2 * q)
    have hp : ∏ j ∈ range (2 * q), T.W (n + 1) j = 1 := by
      rw [two_mul, prod_range_add, ← prod_mul_distrib]
      apply prod_eq_one; intro j _; rw [T.W_add_q hq, mul_inv_cancel₀ (T.W_ne _ _)]
    rw [hp, one_mul] at h
    simp only [mul_one, one_mul, hL]; rw [← h]; push_cast; ring_nf
  have hZ : ∀ n, T.Z (n + L) = T.Z n := by
    intro n; rw [← T.Zper n (q + 1), hL]; push_cast; ring_nf
  have hu0 : ∀ n : ℤ, (fun _ => (1 : K)) n ≠ 0 := fun _ => one_ne_zero
  refine ⟨(T.B (u := fun _ => (1 : K)) (L := L) 0).trace, fun n => ?_⟩
  have g := T.gauge_rel hu0 hJ hZ (fun _ => rfl) (fun _ => rfl) n
  rw [T.trB_const hu0 hJ hZ (fun _ => rfl)] at g
  have hdet : (T.B (u := fun _ => (1 : K)) (L := L) n).det = 1 := by
    unfold B; rw [Matrix.det_mul, det_P]
    rw [show L = (q + 1) * (2 * q) by rw [hL]; ring, T.prod_blocks]
    simp [E, Matrix.det_fin_two]
  rw [hdet] at g
  have e1 : n + 2 * (L : ℤ) = n + 4 * (((q : ℤ) + 1) * q) := by rw [hL]; push_cast; ring
  have e2 : n + (L : ℤ) = n + 2 * (((q : ℤ) + 1) * q) := by rw [hL]; push_cast; ring
  rw [e1, e2] at g
  push_cast
  simpa using g

/-! ## N odd (q odd) -/

noncomputable def rho (n : ℤ) : K := ∏ j ∈ range q, T.W (n + 1) j

theorem rho_ne (n : ℤ) : T.rho n ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => T.W_ne _ _)

theorem rho_succ (hq : Odd q) (n : ℤ) : T.rho (n + 1) = (T.rho n)⁻¹ := by
  have h1 : ∏ j ∈ range q, T.W (n + 1) (j + 1) = T.rho n := by
    have a := prod_range_succ' (fun j => T.W (n + 1) j) q
    have b := prod_range_succ (fun j => T.W (n + 1) j) q
    have e : T.W (n + 1) q = T.W (n + 1) 0 := by
      unfold W
      rw [if_neg (Nat.not_even_iff_odd.mpr hq), if_pos (show Even (0:ℕ) from ⟨0, rfl⟩)]
      have hz := T.zper (n + 1)
      simp only [Nat.cast_zero, add_zero]
      exact inv_eq_of_mul_eq_one_left (by rw [mul_comm]; exact hz)
    rw [b, e] at a
    exact mul_right_cancel₀ (T.W_ne _ _) a.symm
  unfold rho at h1 ⊢
  rw [← h1, ← prod_inv_distrib]
  apply prod_congr rfl; intro j _
  rw [T.W_succ, inv_inv, show n + 1 + 1 = n + 1 + 1 by rfl]

theorem rho_parity (hq : Odd q) (n : ℤ) : T.rho n = if Even n then T.rho 0 else (T.rho 0)⁻¹ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [T.rho_succ hq, ih]
    by_cases h : Even (k : ℤ)
    · rw [if_pos h, if_neg (by rw [Int.even_add_one]; exact not_not.mpr h)]
    · rw [if_neg h, if_pos (by rw [Int.even_add_one]; exact h), inv_inv]
  | pred k ih =>
    have := T.rho_succ hq (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -k by ring, ih] at this
    have hk : Even (-(k : ℤ) - 1) ↔ ¬ Even (-(k : ℤ)) := by
      rw [show -(k : ℤ) - 1 = -k + -1 by ring, Int.even_add]; simp
    have hh : T.rho (-(k : ℤ) - 1) = (if Even (-(k : ℤ)) then T.rho 0 else (T.rho 0)⁻¹)⁻¹ := by
      rw [this, inv_inv]
    rw [hh]
    by_cases h : Even (-(k : ℤ))
    · rw [if_pos h, if_neg (fun h' => hk.mp h' h)]
    · rw [if_neg h, if_pos (hk.mpr h), inv_inv]

theorem odd_case (hq : Odd q) :
    ∃ A B : K, ∀ n : ℤ, T.x (n + 4 * ((q + 1) * q)) - A * T.x (n + 3 * ((q + 1) * q))
      + B * T.x (n + 2 * ((q + 1) * q)) - A * T.x (n + ((q + 1) * q)) + T.x n = 0 := by
  obtain ⟨m, hm⟩ := hq
  set L : ℕ := q * (q + 1) with hL
  have hLe : Even (L : ℤ) := ⟨((m + 1) * q : ℕ), by rw [hL, hm]; push_cast; ring⟩
  set r := T.rho 0 with hr
  have hr0 : r ≠ 0 := T.rho_ne 0
  have hq' : Odd q := ⟨m, hm⟩
  let u : ℤ → K := fun k => if Even k then 1 else r⁻¹
  have hu0 : ∀ k, u k ≠ 0 := by
    intro k; simp only [u]; split_ifs
    · exact one_ne_zero
    · exact inv_ne_zero hr0
  have par2 : ∀ k : ℤ, (Even (k + 2) ↔ Even k) := by intro k; rw [Int.even_add]; simp
  have par1 : ∀ k : ℤ, (Even (k + 1) ↔ ¬ Even k) := fun k => Int.even_add_one
  have parL : ∀ k : ℤ, (Even (k + L) ↔ Even k) := by
    intro k; rw [Int.even_add]; simp [hLe]
  have hu2 : ∀ k, u (k + 2) = u k := by intro k; simp only [u, par2]
  have huL : ∀ k, u (k + L) = u k := by intro k; simp only [u, parL]
  have hJ : ∀ k, T.J (k + L) * u (k + 1) = u (k + 2) * T.J k := by
    intro k
    have h := T.Jk k q
    rw [show (q : ℤ) * (q + 1) = (L : ℤ) by rw [hL]; push_cast; ring] at h
    have h' : T.J (k + L) = T.rho k * T.J k := h
    rw [h', hu2, T.rho_parity hq' k, ← hr]
    simp only [u, par1]
    by_cases hk : Even k
    · simp only [hk, if_true, not_true_eq_false, if_false]; field_simp
    · simp only [hk, if_false, not_false_eq_true, if_true]; field_simp
  have hZ : ∀ k, T.Z (k + L) = T.Z k := by
    intro k; rw [← T.Zper k (m + 1)]; congr 1; rw [hL, hm]; push_cast; ring
  have hdet : ∀ k, (T.B (u := u) (L := L) k).det = r := by
    intro k
    unfold B; rw [Matrix.det_mul, det_P]
    rw [show L = (m + 1) * (2 * q) by rw [hL, hm]; ring, T.prod_blocks]
    simp only [E, Matrix.det_fin_two_of, inv_one, mul_one, mul_zero, sub_zero, u, par1]
    by_cases hk : Even k
    · simp [hk]
    · simp [hk]
  set t := (T.B (u := u) (L := L) 0).trace with ht
  have key : ∀ k : ℤ, (Even k → T.x (k + 2 * L) - t * T.x (k + L) + r * T.x k = 0) ∧
      (¬ Even k → r * T.x (k + 2 * L) - t * T.x (k + L) + T.x k = 0) := by
    intro k
    have g := T.gauge_rel hu0 hJ hZ hu2 huL k
    rw [T.trB_const hu0 hJ hZ hu2, hdet] at g
    simp only [u] at g
    constructor
    · intro hk; simpa [hk] using g
    · intro hk
      simp only [hk, if_false, inv_inv] at g
      have : r * (r * T.x (k + 2 * L) - t * T.x (k + L) + T.x k) = 0 := by
        linear_combination g
      exact (mul_eq_zero.mp this).resolve_left hr0
  refine ⟨t + t * r⁻¹, r + r⁻¹ + t ^ 2 * r⁻¹, fun n => ?_⟩
  have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0
  have e4 : n + 4 * (((q + 1) * q : ℕ) : ℤ) = n + 2 * L + 2 * L := by rw [hL]; push_cast; ring
  have e3 : n + 3 * (((q + 1) * q : ℕ) : ℤ) = n + 2 * L + L := by rw [hL]; push_cast; ring
  have e3' : n + L + 2 * L = n + 2 * L + L := by ring
  have e2 : n + 2 * (((q + 1) * q : ℕ) : ℤ) = n + 2 * L := by rw [hL]; push_cast; ring
  have e2' : n + L + L = n + 2 * L := by ring
  have e1 : n + (((q + 1) * q : ℕ) : ℤ) = n + L := by rw [hL]; push_cast; ring
  push_cast at e4 e3 e2 e1 ⊢
  rw [e4, e3, e2, e1]
  have pL : Even (n + L) ↔ Even n := parL n
  have p2L : Even (n + 2 * L) ↔ Even n := by
    rw [show n + 2 * (L : ℤ) = n + L + L by ring, parL, parL]
  by_cases hn : Even n
  · have R0 := (key n).1 hn
    have R1 := (key (n + L)).1 (pL.mpr hn)
    have R2 := (key (n + 2 * L)).1 (p2L.mpr hn)
    rw [e3', e2'] at R1
    linear_combination R2 - t * r⁻¹ * R1 + r⁻¹ * R0 + (t * T.x (n + L) - T.x n) * hri
  · have R0 := (key n).2 hn
    have R1 := (key (n + L)).2 (by rwa [pL])
    have R2 := (key (n + 2 * L)).2 (by rwa [p2L])
    rw [e3', e2'] at R1
    linear_combination r⁻¹ * R2 - t * r⁻¹ * R1 + R0 + (t * T.x (n + 2 * L + L) - T.x (n + 2 * L + 2 * L)) * hri

end TZ

/-!
# Orbits through generic initial data

With a "positive cone" (contains 1, closed under `+`, `*`, `/`, avoids 0) the `T_z`-system can be
run forwards and backwards for ever without hitting 0. Instances: positive reals, and
subtraction-free rational functions; the latter gives the statement for the cluster variables
themselves, as rational functions of `x₀,…,x_{N-1}, Z₀,…,Z_{N-3}`.
-/

namespace TZGen

structure Cone (K : Type*) [Field K] where
  P : K → Prop
  one : P 1
  add : ∀ {x y}, P x → P y → P (x + y)
  mul : ∀ {x y}, P x → P y → P (x * y)
  div : ∀ {x y}, P x → P y → P (x / y)
  ne : ∀ {x}, P x → x ≠ 0

variable {K : Type*} [Field K] (C : Cone K) (q : ℕ) (Z : ℤ → K)

/-- One step forward: the window `(x n, …, x (n+q+1))` becomes `(x (n+1), …, x (n+q+2))`. -/
noncomputable def fwd (n : ℤ) (w : ℕ → K) : ℕ → K :=
  fun i => if i = q + 1 then Z n * (w (q + 1) * w 1 + 1) / w 0 else w (i + 1)

/-- One step backward (window at time `n+1` to window at time `n`). -/
noncomputable def bwd (n : ℤ) (w : ℕ → K) : ℕ → K :=
  fun i => if i = 0 then Z n * (w q * w 0 + 1) / w (q + 1) else w (i - 1)

def Pos (w : ℕ → K) : Prop := ∀ i ≤ q + 1, C.P (w i)

variable {C q Z}
variable (hZ : ∀ n, C.P (Z n))
include hZ

theorem fwd_pos (n : ℤ) {w : ℕ → K} (hw : Pos C q w) : Pos C q (fwd q Z n w) := by
  intro i hi; unfold fwd; split_ifs with h
  · exact C.div (C.mul (hZ n) (C.add (C.mul (hw _ le_rfl) (hw 1 (by omega))) C.one)) (hw 0 (by omega))
  · exact hw _ (by omega)

theorem bwd_pos (n : ℤ) {w : ℕ → K} (hw : Pos C q w) : Pos C q (bwd q Z n w) := by
  intro i hi; unfold bwd; split_ifs with h
  · exact C.div (C.mul (hZ n) (C.add (C.mul (hw q (by omega)) (hw 0 (by omega))) C.one))
      (hw _ le_rfl)
  · exact hw _ (by omega)

theorem fwd_bwd (n : ℤ) {w : ℕ → K} (hw : Pos C q w) : fwd q Z n (bwd q Z n w) = w := by
  funext i; unfold fwd bwd
  by_cases h : i = q + 1
  · subst h
    simp only [if_true, if_neg (show q + 1 ≠ 0 by omega), if_neg (show (1:ℕ) ≠ 0 by omega),
      Nat.add_sub_cancel, Nat.sub_self]
    have h0 := C.ne (hw 0 (by omega)); have hq1 := C.ne (hw (q + 1) le_rfl)
    have hnum := C.ne (C.mul (hZ n) (C.add (C.mul (hw q (by omega)) (hw 0 (by omega))) C.one))
    field_simp
    exact div_self hnum
  · simp [h]

variable (q Z) in
noncomputable def S (w0 : ℕ → K) : ℕ → ℕ → K
  | 0 => w0
  | k + 1 => fwd q Z k (S w0 k)
variable (q Z) in
noncomputable def Sb (w0 : ℕ → K) : ℕ → ℕ → K
  | 0 => w0
  | k + 1 => bwd q Z (-(k + 1 : ℕ)) (Sb w0 k)

variable (w0 : ℕ → K) (hw0 : Pos C q w0)
include hw0
omit hZ in
theorem S_pos (hZ : ∀ n, C.P (Z n)) : ∀ k, Pos C q (S q Z w0 k)
  | 0 => hw0
  | k + 1 => fwd_pos hZ _ (S_pos hZ k)
omit hZ in
theorem Sb_pos (hZ : ∀ n, C.P (Z n)) : ∀ k, Pos C q (Sb q Z w0 k)
  | 0 => hw0
  | k + 1 => bwd_pos hZ _ (Sb_pos hZ k)

variable (q Z) in
/-- The window at time `n`. -/
noncomputable def st (n : ℤ) : ℕ → K := if 0 ≤ n then S q Z w0 n.toNat else Sb q Z w0 (-n).toNat

theorem st_pos (n : ℤ) : Pos C q (st q Z w0 n) := by
  unfold st; split_ifs
  · exact S_pos w0 hw0 hZ _
  · exact Sb_pos w0 hw0 hZ _

theorem st_succ (n : ℤ) : st q Z w0 (n + 1) = fwd q Z n (st q Z w0 n) := by
  unfold st
  by_cases h0 : 0 ≤ n
  · rw [if_pos (by omega), if_pos h0, show (n + 1).toNat = n.toNat + 1 by omega, S,
      show ((n.toNat : ℕ) : ℤ) = n by omega]
  · rw [if_neg h0]
    have hk : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
    rw [hk, Sb, show (-(((-(n + 1)).toNat + 1 : ℕ) : ℤ)) = n by omega]
    by_cases h1 : 0 ≤ n + 1
    · have : n = -1 := by omega
      subst this
      simp only [Int.reduceNeg, Int.reduceAdd, le_refl, if_true, Int.toNat_zero, neg_zero]
      simp only [S, Sb]
      exact (fwd_bwd hZ _ hw0).symm
    · rw [if_neg h1]
      exact (fwd_bwd hZ _ (Sb_pos w0 hw0 hZ _)).symm

theorem st_shift (n : ℤ) : ∀ k j : ℕ, j + k ≤ q + 1 → st q Z w0 (n + k) j = st q Z w0 n (j + k)
  | 0, j, _ => by simp
  | k + 1, j, h => by
    rw [show n + ((k + 1 : ℕ) : ℤ) = n + k + 1 by push_cast; ring, st_succ hZ w0 hw0, fwd,
      if_neg (by omega), st_shift n k (j + 1) (by omega)]
    congr 1; omega

end TZGen

namespace TZGen
variable {K : Type*} [Field K] {C : Cone K} {q : ℕ} {Z : ℤ → K}

/-- The orbit through a positive window, as a `T_z`-system orbit. -/
noncomputable def toTZ (hZ : ∀ n, C.P (Z n)) (hzper : ∀ n, Z (n + q) * Z n = 1)
    (w0 : ℕ → K) (hw0 : Pos C q w0) : TZ K q where
  x n := st q Z w0 n 0
  Z := Z
  hrec n := by
    have e1 := st_shift hZ w0 hw0 (n + 1) (q + 1) 0 (by omega)
    have e2 := st_shift hZ w0 hw0 n (q + 1) 0 (by omega)
    have e3 := st_shift hZ w0 hw0 n 1 0 (by omega)
    rw [st_succ hZ w0 hw0, fwd, if_pos (by omega)] at e1
    simp only [zero_add] at e1 e2 e3
    rw [show n + 1 + ((q + 1 : ℕ) : ℤ) = n + q + 2 by push_cast; ring] at e1
    rw [show n + ((q + 1 : ℕ) : ℤ) = n + q + 1 by push_cast; ring] at e2
    rw [show n + ((1 : ℕ) : ℤ) = n + 1 by push_cast; ring] at e3
    rw [e1, e2, e3]
    have := C.ne (st_pos hZ w0 hw0 n 0 (by omega))
    field_simp
  zper := hzper
  nx n := C.ne (st_pos hZ w0 hw0 n 0 (by omega))

theorem toTZ_init (hZ : ∀ n, C.P (Z n)) (hzper : ∀ n, Z (n + q) * Z n = 1)
    (w0 : ℕ → K) (hw0 : Pos C q w0) (i : ℕ) (hi : i ≤ q + 1) :
    (toTZ hZ hzper w0 hw0).x i = w0 i := by
  have := st_shift hZ w0 hw0 0 i 0 (by omega)
  simp only [zero_add] at this
  show st q Z w0 (i : ℤ) 0 = w0 i
  rw [this]; simp [st, S]

/-- Coefficients with `Z (n + q) Z n = 1` from `q` free values `z 0, …, z (q-1)`. -/
noncomputable def zfun (q : ℕ) (z : ℤ → K) (n : ℤ) : K :=
  if Even (n / q) then z (n % q) else (z (n % q))⁻¹

theorem zfun_per (hq : 0 < q) (z : ℤ → K) (hz : ∀ n, z n ≠ 0) (n : ℤ) :
    zfun q z (n + q) * zfun q z n = 1 := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : (n + q) / q = n / q + 1 := by
    have := Int.add_mul_ediv_right n 1 hq0; simpa using this
  have h2 : (n + q) % q = n % q := by simp
  unfold zfun; rw [h1, h2]
  have := hz (n % q)
  by_cases h : Even (n / q)
  · rw [if_neg (by rw [Int.even_add_one]; exact not_not.mpr h), if_pos h, inv_mul_cancel₀ this]
  · rw [if_pos (by rw [Int.even_add_one]; exact h), if_neg h, mul_inv_cancel₀ this]

theorem zfun_pos (z : ℤ → K) (hz : ∀ n, C.P (z n)) (n : ℤ) : C.P (zfun q z n) := by
  unfold zfun; split_ifs
  · exact hz _
  · have := C.div C.one (hz (n % q)); rwa [one_div] at this

theorem zfun_init (hq : 0 < q) (z : ℤ → K) (j : ℕ) (hj : j < q) : zfun q z j = z j := by
  have h1 : (j : ℤ) / q = 0 := Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hj)
  have h2 : (j : ℤ) % q = j := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj)
  simp [zfun, h1, h2]

/-! ## Subtraction-free rational functions -/

open MvPolynomial

abbrev R := MvPolynomial ℕ ℚ
abbrev F := FractionRing R

def NN (p : R) : Prop := ∀ m, 0 ≤ p.coeff m

theorem NN_one : NN 1 := by
  intro m; rw [coeff_one]; split_ifs <;> norm_num

theorem NN_X (j : ℕ) : NN (X j) := by
  intro m; rw [coeff_X']; split_ifs <;> norm_num

theorem NN_add {p q : R} (hp : NN p) (hq : NN q) : NN (p + q) := by
  intro m; simpa using add_nonneg (hp m) (hq m)

theorem NN_mul {p q : R} (hp : NN p) (hq : NN q) : NN (p * q) := by
  intro m; rw [coeff_mul]; exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp _) (hq _))

theorem NN_add_ne {p q : R} (hp : NN p) (hq : NN q) (h : p ≠ 0) : p + q ≠ 0 := by
  intro hpq; apply h; apply MvPolynomial.ext; intro m
  have := congrArg (fun r : R => r.coeff m) hpq
  simp at this ⊢
  linarith [hp m, hq m]

def SF (x : F) : Prop :=
  ∃ p q : R, NN p ∧ NN q ∧ p ≠ 0 ∧ q ≠ 0 ∧ x = algebraMap R F p / algebraMap R F q

theorem am_ne {p : R} (h : p ≠ 0) : algebraMap R F p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr h

noncomputable def SFcone : Cone F where
  P := SF
  one := ⟨1, 1, NN_one, NN_one, one_ne_zero, one_ne_zero, by simp⟩
  add := by
    rintro x y ⟨p, q, hp, hq, hp0, hq0, rfl⟩ ⟨r, s, hr, hs, hr0, hs0, rfl⟩
    refine ⟨p * s + r * q, q * s, NN_add (NN_mul hp hs) (NN_mul hr hq), NN_mul hq hs,
      NN_add_ne (NN_mul hp hs) (NN_mul hr hq) (mul_ne_zero hp0 hs0), mul_ne_zero hq0 hs0, ?_⟩
    have := am_ne hq0; have := am_ne hs0
    simp only [map_add, map_mul]; field_simp
  mul := by
    rintro x y ⟨p, q, hp, hq, hp0, hq0, rfl⟩ ⟨r, s, hr, hs, hr0, hs0, rfl⟩
    refine ⟨p * r, q * s, NN_mul hp hr, NN_mul hq hs, mul_ne_zero hp0 hr0,
      mul_ne_zero hq0 hs0, ?_⟩
    simp only [map_mul]; field_simp
  div := by
    rintro x y ⟨p, q, hp, hq, hp0, hq0, rfl⟩ ⟨r, s, hr, hs, hr0, hs0, rfl⟩
    refine ⟨p * s, q * r, NN_mul hp hs, NN_mul hq hr, mul_ne_zero hp0 hs0,
      mul_ne_zero hq0 hr0, ?_⟩
    have := am_ne hq0; have := am_ne hs0; have := am_ne hr0
    simp only [map_mul]; field_simp
  ne := by
    rintro x ⟨p, q, hp, hq, hp0, hq0, rfl⟩
    exact div_ne_zero (am_ne hp0) (am_ne hq0)

theorem SF_X (j : ℕ) : SF (algebraMap R F (X j)) :=
  ⟨X j, 1, NN_X j, NN_one, X_ne_zero j, one_ne_zero, by simp⟩

/-- Initial cluster `x₀, …, x_{q+1}` (variables `0, …, q+1`) and coefficients
`Z₀, …, Z_{q-1}` (variables `q+2, …, 2q+1`). -/
noncomputable def w0 (q : ℕ) : ℕ → F := fun i => algebraMap R F (X i)
noncomputable def z0 (q : ℕ) : ℤ → F := fun j => algebraMap R F (X (q + 2 + j.toNat))

theorem w0_pos : Pos SFcone q (w0 q) := fun i _ => SF_X i
theorem z0_pos (q : ℕ) (j : ℤ) : SFcone.P (z0 q j) := SF_X _

/-- The cluster `T_z`-system orbit of `Ã_{1,N-1}`, `N = q + 2`, `q ≥ 1`, with all variables
rational functions of the initial cluster and coefficients. -/
noncomputable def cluster (q : ℕ) (hq : 0 < q) : TZ F q :=
  toTZ (C := SFcone) (zfun_pos (z0 q) (z0_pos q))
    (zfun_per hq (z0 q) (fun j => SFcone.ne (z0_pos q j))) (w0 q) w0_pos

theorem cluster_x_init (q : ℕ) (hq : 0 < q) (i : ℕ) (hi : i ≤ q + 1) :
    (cluster q hq).x i = algebraMap R F (X i) :=
  toTZ_init _ _ _ _ i hi

theorem cluster_Z_init (q : ℕ) (hq : 0 < q) (j : ℕ) (hj : j < q) :
    (cluster q hq).Z j = algebraMap R F (X (q + 2 + j)) := by
  show zfun q (z0 q) j = _
  rw [zfun_init hq _ j hj]; simp [z0]

/-- **Hone–Inoue conjecture, N = q + 2 even**, for the cluster variables. -/
theorem hone_inoue_even_cluster (q : ℕ) (hq : 0 < q) (he : Even q) :
    ∃ Cc : F, ∀ n : ℤ, (cluster q hq).x (n + 4 * ((q + 1) * q))
      - Cc * (cluster q hq).x (n + 2 * ((q + 1) * q)) + (cluster q hq).x n = 0 :=
  (cluster q hq).even_case he

/-- **Hone–Inoue conjecture, N = q + 2 odd**, for the cluster variables. -/
theorem hone_inoue_odd_cluster (q : ℕ) (hq : 0 < q) (ho : Odd q) :
    ∃ A B : F, ∀ n : ℤ, (cluster q hq).x (n + 4 * ((q + 1) * q))
      - A * (cluster q hq).x (n + 3 * ((q + 1) * q)) + B * (cluster q hq).x (n + 2 * ((q + 1) * q))
      - A * (cluster q hq).x (n + ((q + 1) * q)) + (cluster q hq).x n = 0 :=
  (cluster q hq).odd_case ho

/-! ## Positive real data -/

def posCone : Cone ℝ where
  P x := 0 < x
  one := one_pos
  add := fun hx hy => add_pos hx hy
  mul := fun hx hy => mul_pos hx hy
  div := fun hx hy => div_pos hx hy
  ne := fun hx => hx.ne'

/-- Every real orbit with positive initial values and positive coefficients
`Z₀, …, Z_{N-3}` satisfies the conjectured relation (here for both parities at once). -/
theorem hone_inoue_real (q : ℕ) (hq : 0 < q) (z : ℤ → ℝ) (hz : ∀ j, 0 < z j)
    (w : ℕ → ℝ) (hw : ∀ i ≤ q + 1, 0 < w i) :
    let T := toTZ (C := posCone) (zfun_pos z hz) (zfun_per hq z (fun j => (hz j).ne')) w hw
    (Even q → ∃ Cc : ℝ, ∀ n : ℤ, T.x (n + 4 * ((q + 1) * q)) - Cc * T.x (n + 2 * ((q + 1) * q))
        + T.x n = 0) ∧
    (Odd q → ∃ A B : ℝ, ∀ n : ℤ, T.x (n + 4 * ((q + 1) * q)) - A * T.x (n + 3 * ((q + 1) * q))
        + B * T.x (n + 2 * ((q + 1) * q)) - A * T.x (n + ((q + 1) * q)) + T.x n = 0) :=
  ⟨fun he => TZ.even_case _ he, fun ho => TZ.odd_case _ ho⟩

end TZGen

#print axioms TZ.even_case
#print axioms TZ.odd_case
#print axioms TZGen.hone_inoue_even_cluster
#print axioms TZGen.hone_inoue_odd_cluster
#print axioms TZGen.hone_inoue_real
