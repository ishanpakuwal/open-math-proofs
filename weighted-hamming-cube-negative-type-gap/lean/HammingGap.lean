import Mathlib

open Finset Matrix

namespace DW

variable {n : ℕ}

/-- `bil w B a b = Σ_k w_k (Σ_i B_ik a_i)(Σ_j B_jk b_j)`. -/
noncomputable def bil (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n → ℝ) : ℝ :=
  ∑ k, (w k : ℝ) * ((∑ i, (B i k : ℝ) * a i) * (∑ j, (B j k : ℝ) * b j))

/-- The Gram matrix `G = B W Bᵀ` over `ℤ`. -/
def G (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  B * Matrix.diagonal (fun k => (w k : ℤ)) * Bᵀ

theorem G_apply (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    G w B i j = ∑ k, B i k * (w k : ℤ) * B j k := by
  simp [G, Matrix.mul_apply, Matrix.diagonal, Finset.sum_ite_eq']

theorem G_symm (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    G w B i j = G w B j i := by
  rw [G_apply, G_apply]; exact Finset.sum_congr rfl fun k _ => by ring

theorem det_G (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) :
    (G w B).det = (∏ k, (w k : ℤ)) * B.det ^ 2 := by
  simp [G, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]; ring

theorem bil_eq (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n → ℝ) :
    bil w B a b = ∑ i, ∑ j, a i * (G w B i j : ℝ) * b j := by
  set f : Fin n → Fin n → Fin n → ℝ := fun k i j => (w k : ℝ) * ((B i k : ℝ) * a i) * ((B j k : ℝ) * b j)
  have h1 : bil w B a b = ∑ k, ∑ i, ∑ j, f k i j := by
    simp only [bil, f, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, a i * (G w B i j : ℝ) * b j = ∑ i, ∑ j, ∑ k, f k i j := by
    simp only [G_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul,
      Finset.mul_sum, f]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem bil_self_nonneg (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (a : Fin n → ℝ) :
    0 ≤ bil w B a a :=
  Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)

theorem bil_cs (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n → ℝ) :
    bil w B a b ^ 2 ≤ bil w B a a * bil w B b b := by
  set α : Fin n → ℝ := fun k => ∑ i, (B i k : ℝ) * a i
  set β : Fin n → ℝ := fun k => ∑ j, (B j k : ℝ) * b j
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => Real.sqrt (w k) * α k) (fun k => Real.sqrt (w k) * β k)
  have e : ∀ k, Real.sqrt (w k) * Real.sqrt (w k) = (w k : ℝ) :=
    fun k => Real.mul_self_sqrt (Nat.cast_nonneg _)
  have e1 : ∑ k, Real.sqrt (w k) * α k * (Real.sqrt (w k) * β k) = bil w B a b := by
    simp only [bil]; exact Finset.sum_congr rfl fun k _ => by
      rw [show Real.sqrt (w k) * α k * (Real.sqrt (w k) * β k) = (Real.sqrt (w k) * Real.sqrt (w k)) * (α k * β k) by ring, e k]
  have e2 : ∑ k, (Real.sqrt (w k) * α k) ^ 2 = bil w B a a := by
    simp only [bil]; exact Finset.sum_congr rfl fun k _ => by
      rw [show (Real.sqrt (w k) * α k) ^ 2 = (Real.sqrt (w k) * Real.sqrt (w k)) * (α k * α k) by ring, e k]
  have e3 : ∑ k, (Real.sqrt (w k) * β k) ^ 2 = bil w B b b := by
    simp only [bil]; exact Finset.sum_congr rfl fun k _ => by
      rw [show (Real.sqrt (w k) * β k) ^ 2 = (Real.sqrt (w k) * Real.sqrt (w k)) * (β k * β k) by ring, e k]
  rw [e1, e2, e3] at h; exact h

/-- adjugate of `G`, over `ℤ`. -/
def A (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ := (G w B).adjugate

/-- `m_S = 1_Sᵀ adj(G) 1_S`. -/
def mS (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) : ℤ :=
  ∑ i ∈ S, ∑ j ∈ S, A w B i j

/-- `u_S = adj(G) 1_S`. -/
noncomputable def u (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) :
    Fin n → ℝ := fun i => ∑ l ∈ S, (A w B i l : ℝ)

theorem GA (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (j l : Fin n) :
    ∑ i, (G w B j i : ℝ) * (A w B i l : ℝ) = if j = l then ((G w B).det : ℝ) else 0 := by
  have h := congrFun (congrFun (Matrix.mul_adjugate (G w B)) j) l
  rw [Matrix.mul_apply] at h
  have h' := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [Int.cast_sum, Int.cast_mul] at h'
  rw [A, h']
  simp [Matrix.smul_apply, Matrix.one_apply]

theorem bil_u (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) (b : Fin n → ℝ) :
    bil w B (u w B S) b = ((G w B).det : ℝ) * ∑ j ∈ S, b j := by
  rw [bil_eq]
  have : ∀ j, ∑ i, u w B S i * (G w B i j : ℝ) = if j ∈ S then ((G w B).det : ℝ) else 0 := by
    intro j
    simp only [u, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ l, ∑ i, (A w B i l : ℝ) * (G w B i j : ℝ) = if j = l then ((G w B).det : ℝ) else 0 := by
      intro l; rw [← GA]; exact Finset.sum_congr rfl fun i _ => by rw [G_symm]; ring
    simp only [this, Finset.sum_ite_eq]
  calc ∑ i, ∑ j, u w B S i * (G w B i j : ℝ) * b j
      = ∑ j, (∑ i, u w B S i * (G w B i j : ℝ)) * b j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ = ((G w B).det : ℝ) * ∑ j ∈ S, b j := by
        simp only [this, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

theorem bil_uu (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) :
    bil w B (u w B S) (u w B S) = ((G w B).det : ℝ) * (mS w B S : ℝ) := by
  rw [bil_u]; simp [u, mS]

end DW

namespace DW
open Finset Matrix

variable {n : ℕ}

/-- `P i` is the `i`-th row of `B̂` with a zero row in front (`x₀ = 0`). -/
noncomputable def P (B : Matrix (Fin n) (Fin n) ℤ) : Fin (n + 1) → Fin n → ℝ :=
  Fin.cons 0 (fun i k => (B i k : ℝ))

/-- The points of `X ⊆ H_W`: `x_i = W x̂_i`. -/
noncomputable def pt (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (i : Fin (n + 1)) : Fin n → ℝ :=
  fun k => (w k : ℝ) * P B i k

/-- `ℓ₁` distance matrix `D_X`. -/
noncomputable def D (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin (n + 1)) : ℝ :=
  ∑ k, |pt w B i k - pt w B j k|

/-- The `1`-negative type gap `Γ₁(X)` (eq. (2.2) with `p = 1`): the largest `Γ ≥ 0` with
`Γ ‖ξ‖₁² + 2⟨D ξ, ξ⟩ ≤ 0` for all `ξ` with `Σ ξ = 0`. -/
noncomputable def gap1 (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  sSup {Γ : ℝ | 0 ≤ Γ ∧ ∀ ξ : Fin (n + 1) → ℝ, ∑ i, ξ i = 0 →
    Γ * (∑ i, |ξ i|) ^ 2 + 2 * ∑ i, ∑ j, D w B i j * ξ i * ξ j ≤ 0}

def Is01 (B : Matrix (Fin n) (Fin n) ℤ) : Prop := ∀ i k, B i k = 0 ∨ B i k = 1

theorem P01 {B : Matrix (Fin n) (Fin n) ℤ} (hB : Is01 B) (i : Fin (n + 1)) (k : Fin n) :
    P B i k = 0 ∨ P B i k = 1 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · left; simp [P]
  · simp only [P, Fin.cons_succ]
    rcases hB i k with h | h <;> simp [h]

theorem abs01 {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) : |a - b| = a + b - 2 * a * b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem D_eq {B : Matrix (Fin n) (Fin n) ℤ} (w : Fin n → ℕ) (hB : Is01 B) (i j : Fin (n + 1)) :
    D w B i j = ∑ k, (w k : ℝ) * (P B i k + P B j k - 2 * P B i k * P B j k) := by
  simp only [D, pt]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs01 (P01 hB i k) (P01 hB j k)]

theorem sumP (B : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin (n + 1) → ℝ) (k : Fin n) :
    ∑ i, P B i k * ξ i = ∑ i, (B i k : ℝ) * ξ (Fin.succ i) := by
  rw [Fin.sum_univ_succ]; simp [P]

theorem swap3 {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → ι → κ → ℝ) :
    ∑ i : ι, ∑ j : ι, ∑ k : κ, f i j k = ∑ k : κ, ∑ i : ι, ∑ j : ι, f i j k := by
  calc ∑ i : ι, ∑ j : ι, ∑ k : κ, f i j k = ∑ i : ι, ∑ k : κ, ∑ j : ι, f i j k :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : κ, ∑ i : ι, ∑ j : ι, f i j k := Finset.sum_comm

theorem quad_k (B : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin (n + 1) → ℝ) (h0 : ∑ i, ξ i = 0) (k : Fin n) :
    ∑ i, ∑ j, (P B i k + P B j k - 2 * P B i k * P B j k) * ξ i * ξ j
      = -2 * (∑ i, P B i k * ξ i) ^ 2 := by
  have h1 : ∑ i, ∑ j, (P B i k + P B j k - 2 * P B i k * P B j k) * ξ i * ξ j
      = (∑ i, P B i k * ξ i) * (∑ j, ξ j) + (∑ i, ξ i) * (∑ j, P B j k * ξ j)
        - 2 * ((∑ i, P B i k * ξ i) * (∑ j, P B j k * ξ j)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h0]; ring

theorem quad_eq {B : Matrix (Fin n) (Fin n) ℤ} (w : Fin n → ℕ) (hB : Is01 B) (ξ : Fin (n + 1) → ℝ)
    (h0 : ∑ i, ξ i = 0) :
    ∑ i, ∑ j, D w B i j * ξ i * ξ j = -2 * bil w B (fun i => ξ (Fin.succ i)) (fun i => ξ (Fin.succ i)) := by
  have e1 : ∑ i, ∑ j, D w B i j * ξ i * ξ j
      = ∑ i, ∑ j, ∑ k, (w k : ℝ) * ((P B i k + P B j k - 2 * P B i k * P B j k) * ξ i * ξ j) := by
    simp only [D_eq w hB, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [e1, swap3]
  have e2 : ∀ k : Fin n, ∑ i, ∑ j, (w k : ℝ) * ((P B i k + P B j k - 2 * P B i k * P B j k) * ξ i * ξ j)
      = (w k : ℝ) * (-2 * (∑ i, P B i k * ξ i) ^ 2) := by
    intro k; rw [← quad_k B ξ h0 k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  simp only [e2, bil]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← sumP]; ring

end DW

namespace DW
open Finset Matrix

variable {n : ℕ}

theorem abs_eq_max (x : ℝ) : |x| = 2 * max x 0 - x := by
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]; ring
  · rw [abs_of_nonneg h, max_eq_left h]; ring

theorem abs_eq_max' (x : ℝ) : |x| = 2 * max (-x) 0 + x := by
  have := abs_eq_max (-x); rw [abs_neg] at this; linarith

/-- `‖ξ‖₁ ≥ 2 |Σ_{i∈S} ξ_{i+1}|` when `Σ ξ = 0`. -/
theorem l1_ge (ξ : Fin (n + 1) → ℝ) (h0 : ∑ i, ξ i = 0) (S : Finset (Fin n)) :
    2 * |∑ i ∈ S, ξ (Fin.succ i)| ≤ ∑ i, |ξ i| := by
  set T : Finset (Fin (n + 1)) := S.map (Fin.succEmb n)
  have hT : ∑ i ∈ T, ξ i = ∑ i ∈ S, ξ (Fin.succ i) := by simp [T]
  have hTc : ∑ i ∈ Tᶜ, ξ i = - ∑ i ∈ T, ξ i := by
    have := Finset.sum_add_sum_compl T ξ; linarith
  have h1 : |∑ i ∈ T, ξ i| ≤ ∑ i ∈ T, |ξ i| := Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ i ∈ Tᶜ, ξ i| ≤ ∑ i ∈ Tᶜ, |ξ i| := Finset.abs_sum_le_sum_abs _ _
  rw [hTc, abs_neg] at h2
  have := Finset.sum_add_sum_compl T (fun i => |ξ i|)
  rw [← hT]; linarith

/-- There is `S` with `‖ξ‖₁ = 2 |Σ_{i∈S} ξ_{i+1}|` when `Σ ξ = 0`. -/
theorem l1_eq (ξ : Fin (n + 1) → ℝ) (h0 : ∑ i, ξ i = 0) :
    ∃ S : Finset (Fin n), ∑ i, |ξ i| = 2 * |∑ i ∈ S, ξ (Fin.succ i)| := by
  rcases le_or_gt (ξ 0) 0 with h | h
  · refine ⟨Finset.univ.filter (fun i => 0 < ξ (Fin.succ i)), ?_⟩
    have e : ∑ i, |ξ i| = 2 * ∑ i, max (ξ i) 0 := by
      simp only [abs_eq_max, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, sub_zero]
    rw [e, Fin.sum_univ_succ, max_eq_right h, zero_add, Finset.sum_filter]
    have : ∀ i : Fin n, max (ξ (Fin.succ i)) 0 = if 0 < ξ (Fin.succ i) then ξ (Fin.succ i) else 0 := by
      intro i; split_ifs with hi
      · exact max_eq_left hi.le
      · exact max_eq_right (not_lt.1 hi)
    simp only [this]
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => by split_ifs with hi <;> [exact hi.le; exact le_rfl])]
  · refine ⟨Finset.univ.filter (fun i => ξ (Fin.succ i) < 0), ?_⟩
    have e : ∑ i, |ξ i| = 2 * ∑ i, max (-ξ i) 0 := by
      simp only [abs_eq_max', Finset.sum_add_distrib, ← Finset.mul_sum, h0, add_zero]
    rw [e, Fin.sum_univ_succ, max_eq_right (by linarith), zero_add, Finset.sum_filter]
    have : ∀ i : Fin n, max (-ξ (Fin.succ i)) 0 = -(if ξ (Fin.succ i) < 0 then ξ (Fin.succ i) else 0) := by
      intro i; split_ifs with hi
      · exact max_eq_left (by linarith)
      · rw [neg_zero]; exact max_eq_right (by linarith [not_lt.1 hi])
    simp only [this, Finset.sum_neg_distrib]
    rw [abs_of_nonpos (Finset.sum_nonpos fun i _ => by split_ifs with hi <;> [exact hi.le; exact le_rfl])]

end DW

namespace DW
open Finset Matrix

variable {n : ℕ}

theorem detG_pos (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    (0 : ℝ) < ((G w B).det : ℝ) := by
  rw [det_G]
  have h1 : (0 : ℤ) < ∏ k, (w k : ℤ) := Finset.prod_pos fun k _ => by exact_mod_cast hw k
  have h2 : (0 : ℤ) < B.det ^ 2 := by positivity
  exact_mod_cast mul_pos h1 h2

theorem bil_pos (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (a : Fin n → ℝ) (ha : a ≠ 0) : 0 < bil w B a a := by
  set BR : Matrix (Fin n) (Fin n) ℝ := B.map (Int.cast : ℤ → ℝ)
  have hdet : BR.det ≠ 0 := by
    rw [show BR = (Int.castRingHom ℝ).mapMatrix B from rfl, ← RingHom.map_det]
    simpa using hB
  have hv : a ᵥ* BR ≠ 0 := by
    intro h0
    exact hdet ((Matrix.exists_vecMul_eq_zero_iff).1 ⟨a, ha, h0⟩)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  have hk' : ∑ i, (B i k : ℝ) * a i ≠ 0 := by
    intro h; apply hk; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, BR, Matrix.map_apply]
    rw [← h]; exact Finset.sum_congr rfl fun i _ => by ring
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun k => (w k : ℝ) *
    ((∑ i, (B i k : ℝ) * a i) * (∑ j, (B j k : ℝ) * a j)))
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)) (Finset.mem_univ k))
  exact mul_pos (by exact_mod_cast hw k) (mul_self_pos.2 hk')

theorem mS_pos (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (S : Finset (Fin n)) (hS : S.Nonempty) : (0 : ℝ) < (mS w B S : ℝ) := by
  have hd := detG_pos w hw B hB
  obtain ⟨j, hj⟩ := hS
  have hu : u w B S ≠ 0 := by
    intro h0
    have := bil_u w B S (Pi.single j 1)
    rw [h0] at this
    simp only [bil, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul, mul_zero] at this
    rw [Finset.sum_pi_single' j 1 S] at this
    simp [hj] at this
    exact hd.ne' this.symm
  have := bil_pos w hw B hB _ hu
  rw [bil_uu] at this
  exact pos_of_mul_pos_right this hd.le

/-- `M = max_{S} 1_Sᵀ adj(G) 1_S`. -/
def Mmax (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  (Finset.univ : Finset (Finset (Fin n))).sup' Finset.univ_nonempty (mS w B)

theorem mS_le (w : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) :
    mS w B S ≤ Mmax w B := Finset.le_sup' (mS w B) (Finset.mem_univ S)

theorem Mmax_pos (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (hn : 1 ≤ n) : (0 : ℝ) < (Mmax w B : ℝ) := by
  have h := mS_pos w hw B hB Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
  exact lt_of_lt_of_le h (by exact_mod_cast mS_le w B _)

/-- **Formula for the gap.** `Γ₁(X) = det G / max_S 1_Sᵀ adj(G) 1_S`. -/
theorem gap1_eq (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (B : Matrix (Fin n) (Fin n) ℤ) (h01 : Is01 B)
    (hB : B.det ≠ 0) (hn : 1 ≤ n) :
    gap1 w B = ((G w B).det : ℝ) / (Mmax w B : ℝ) := by
  have hd := detG_pos w hw B hB
  have hM := Mmax_pos w hw B hB hn
  set d : ℝ := ((G w B).det : ℝ)
  set M : ℝ := (Mmax w B : ℝ)
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨div_nonneg hd.le hM.le, fun ξ h0 => ?_⟩
    rw [quad_eq w h01 ξ h0]
    set ξ' : Fin n → ℝ := fun i => ξ (Fin.succ i)
    obtain ⟨S, hS⟩ := l1_eq ξ h0
    rw [hS]
    have cs := bil_cs w B (u w B S) ξ'
    rw [bil_u, bil_uu] at cs
    have hmS : (mS w B S : ℝ) ≤ M := by simp only [M]; exact_mod_cast mS_le w B S
    have hQ := bil_self_nonneg w B ξ'
    set s := ∑ i ∈ S, ξ' i
    set Q := bil w B ξ' ξ'
    have h1 : d ^ 2 * s ^ 2 ≤ d * M * Q := by
      calc d ^ 2 * s ^ 2 = (d * s) ^ 2 := by ring
        _ ≤ d * (mS w B S : ℝ) * Q := cs
        _ ≤ d * M * Q := by gcongr
    have h2 : d * s ^ 2 ≤ M * Q := by
      have : d * (d * s ^ 2) ≤ d * (M * Q) := by linarith
      exact le_of_mul_le_mul_left this hd
    have h3 : d / M * (2 * |s|) ^ 2 = 4 * (d * s ^ 2) / M := by rw [mul_pow, sq_abs]; ring
    rw [h3]
    have : 4 * (d * s ^ 2) / M ≤ 4 * Q := by rw [div_le_iff₀ hM]; linarith
    linarith
  · rintro Γ ⟨hΓ0, hΓ⟩
    obtain ⟨S, -, hSM⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Finset (Fin n))) (mS w B)
    set v := u w B S
    set ξ : Fin (n + 1) → ℝ := Fin.cons (-∑ i, v i) v
    have h0 : ∑ i, ξ i = 0 := by simp [ξ, Fin.sum_univ_succ]
    have hξ' : (fun i => ξ (Fin.succ i)) = v := by funext i; simp [ξ]
    have key := hΓ ξ h0
    rw [quad_eq w h01 ξ h0, hξ', bil_uu] at key
    have hsum : ∑ i ∈ S, ξ (Fin.succ i) = (mS w B S : ℝ) := by
      simp [ξ, v, u, mS]
    have hl := l1_ge ξ h0 S
    rw [hsum] at hl
    have hMS : (mS w B S : ℝ) = M := by simp only [M, Mmax]; rw [← hSM]
    rw [hMS, abs_of_pos hM] at hl
    have h4 : Γ * (2 * M) ^ 2 ≤ Γ * (∑ i, |ξ i|) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hl 2) hΓ0
    rw [hMS] at key
    rw [le_div_iff₀ hM]
    nlinarith

/-- **Doust–Weston integrality observation.** For positive integer weights and an affinely
independent `(n+1)`-point `X ⊆ H_W` (normalized so `x₀ = 0`, rows of `B̂` the other points),
`(∏ w_k) det(B̂)² / Γ₁(X)` is the integer `max_S 1_Sᵀ adj(B̂ W B̂ᵀ) 1_S`. -/
theorem doust_weston_integer (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (B : Matrix (Fin n) (Fin n) ℤ)
    (h01 : Is01 B) (hB : B.det ≠ 0) (hn : 1 ≤ n) :
    ((∏ k, (w k : ℝ)) * (B.det : ℝ) ^ 2) / gap1 w B = (Mmax w B : ℝ) := by
  have hd := detG_pos w hw B hB
  rw [gap1_eq w hw B h01 hB hn]
  have e : ((G w B).det : ℝ) = (∏ k, (w k : ℝ)) * (B.det : ℝ) ^ 2 := by
    rw [det_G]; push_cast; ring
  rw [← e, div_div_cancel₀ hd.ne']

theorem doust_weston_integer' (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (B : Matrix (Fin n) (Fin n) ℤ)
    (h01 : Is01 B) (hB : B.det ≠ 0) (hn : 1 ≤ n) :
    ∃ N : ℤ, ((∏ k, (w k : ℝ)) * (B.det : ℝ) ^ 2) / gap1 w B = N :=
  ⟨Mmax w B, doust_weston_integer w hw B h01 hB hn⟩

end DW

#print axioms DW.doust_weston_integer'
#print axioms DW.gap1_eq
