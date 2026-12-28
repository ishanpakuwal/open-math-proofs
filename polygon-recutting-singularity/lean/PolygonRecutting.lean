import Mathlib
open Polynomial

noncomputable section
namespace Recut

/-- conjugation -/
local notation "cj" => (starRingEnd ℂ)

/-- Four polynomials in `t = μ^2` encoding a 2×2 Lax transport matrix with parity built in. -/
@[ext] structure Q4 where
  a : ℂ[X]
  b : ℂ[X]
  c : ℂ[X]
  d : ℂ[X]

def Q4.one : Q4 := ⟨1, 0, 0, 1⟩

/-- multiplication by the Lax matrix `μ - [[0,e],[conj e,0]]`; `odd` is the parity of the current row. -/
def upd : Bool → ℂ → Q4 → Q4
  | true, e, q => ⟨X * q.a - C e * q.c, q.b - C e * q.d, q.c - C (cj e) * q.a, X * q.d - C (cj e) * q.b⟩
  | false, e, q => ⟨q.a - C e * q.c, X * q.b - C e * q.d, X * q.c - C (cj e) * q.a, q.d - C (cj e) * q.b⟩

/-- refactorization (quad) identity -/
theorem upd_quad (o : Bool) (e e' f f' : ℂ) (q : Q4) (hs : e + e' = f + f')
    (hp : e' * cj e = f' * cj f) :
    upd (!o) e' (upd o e q) = upd (!o) f' (upd o f q) := by
  have hp' : cj e' * e = cj f' * f := by
    have := congrArg cj hp; simpa [map_mul, mul_comm] using this
  have hs' : cj e + cj e' = cj f + cj f' := by
    have := congrArg cj hs; simpa [map_add] using this
  have h1 : C e + C e' = C f + C f' := by rw [← C_add, ← C_add, hs]
  have h2 : C e' * C (cj e) = C f' * C (cj f) := by rw [← C_mul, ← C_mul, hp]
  have h3 : C (cj e') * C e = C (cj f') * C f := by rw [← C_mul, ← C_mul, hp']
  have h4 : C (cj e) + C (cj e') = C (cj f) + C (cj f') := by rw [← C_add, ← C_add, hs']
  cases o <;> simp only [upd, Bool.not_false, Bool.not_true] <;> ext1 <;> dsimp only
  · linear_combination (-X * q.c) * h1 + q.a * h2
  · linear_combination (-q.d) * h1 + q.b * h2
  · linear_combination (-q.a) * h4 + q.c * h3
  · linear_combination (-X * q.b) * h4 + q.d * h3
  · linear_combination (-q.c) * h1 + q.a * h2
  · linear_combination (-X * q.d) * h1 + q.b * h2
  · linear_combination (-X * q.a) * h4 + q.c * h3
  · linear_combination (-q.b) * h4 + q.d * h3

/-- kernel condition at the node `t = |y|^2` with kernel vector `(y, μ)` -/
def Ker : Bool → Q4 → ℂ → Prop
  | true, q, y => y * q.a.eval (y * cj y) + q.b.eval (y * cj y) = 0 ∧
      y * q.c.eval (y * cj y) + (y * cj y) * q.d.eval (y * cj y) = 0
  | false, q, y => y * q.a.eval (y * cj y) + (y * cj y) * q.b.eval (y * cj y) = 0 ∧
      y * q.c.eval (y * cj y) + q.d.eval (y * cj y) = 0

theorem ker_upd (o : Bool) (e : ℂ) (q : Q4) (y : ℂ) (h : Ker o q y) : Ker (!o) (upd o e q) y := by
  cases o <;> simp only [Ker, upd, Bool.not_false, Bool.not_true] at h ⊢ <;>
    obtain ⟨h1, h2⟩ := h <;> simp only [eval_sub, eval_mul, eval_X, eval_C] <;> constructor
  all_goals first
    | linear_combination 1 * h1 - e * h2
    | linear_combination 1 * h2 - e * h1
    | linear_combination 1 * h1 - cj e * h2
    | linear_combination 1 * h2 - cj e * h1
    | linear_combination 1 * h1 - (y*cj y)*e * h2
    | linear_combination 1 * h2 - (y*cj y)*e * h1
    | linear_combination 1 * h1 - (y*cj y)*cj e * h2
    | linear_combination 1 * h2 - (y*cj y)*cj e * h1
    | linear_combination 1 * h1 - 0 * h2
    | linear_combination 1 * h2 - 0 * h1
    | linear_combination (y * cj y) * h1 - e * h2
    | linear_combination (y * cj y) * h2 - e * h1
    | linear_combination (y * cj y) * h1 - cj e * h2
    | linear_combination (y * cj y) * h2 - cj e * h1
    | linear_combination (y * cj y) * h1 - (y*cj y)*e * h2
    | linear_combination (y * cj y) * h2 - (y*cj y)*e * h1
    | linear_combination (y * cj y) * h1 - (y*cj y)*cj e * h2
    | linear_combination (y * cj y) * h2 - (y*cj y)*cj e * h1
    | linear_combination (y * cj y) * h1 - 0 * h2
    | linear_combination (y * cj y) * h2 - 0 * h1

theorem ker_base (y : ℂ) : Ker true (upd false y Q4.one) y := by
  simp only [Ker, upd, Q4.one]
  simp only [eval_sub, eval_mul, eval_X, eval_C, eval_one, eval_zero]
  constructor <;> ring

/-- reflection of `a` in the perpendicular bisector of `[b,d]` -/
def refl (a b d : ℂ) : ℂ := (b + d) / 2 - (d - b) / cj (d - b) * cj (a - (b + d) / 2)

theorem refl_prod (a b d : ℂ) (hbd : b ≠ d) :
    (refl a b d - b) * cj (b - a) = (refl a b d - d) * cj (d - a) := by
  have h : cj (d - b) ≠ 0 := by
    rw [_root_.map_ne_zero]; exact sub_ne_zero.mpr (Ne.symm hbd)
  unfold refl
  simp only [map_sub, map_add, map_div₀, map_ofNat] at h ⊢
  field_simp
  ring

end Recut

open Polynomial

noncomputable section
namespace Recut

local notation "cj" => (starRingEnd ℂ)

/-- transport from the bottom row along left neighbours -/
def P (Z : ℤ → ℕ → ℂ) : ℤ → ℕ → Q4
  | _, 0 => Q4.one
  | i, j+1 => upd (Nat.bodd j) (Z i (j+1) - Z (i-1) j) (P Z (i-1) j)

theorem P_succ (Z : ℤ → ℕ → ℂ) (i : ℤ) (j : ℕ) :
    P Z i (j+1) = upd (Nat.bodd j) (Z i (j+1) - Z (i-1) j) (P Z (i-1) j) := rfl

section
variable (Z : ℤ → ℕ → ℂ) (y : ℤ → ℂ) (n : ℕ)
  (h0 : ∀ i : ℤ, Z (2*i) 0 = 0) (h1 : ∀ i : ℤ, Z (2*i+1) 1 = y i)
  (hrec : ∀ (i : ℤ) (j : ℕ), Z i (j+2) = refl (Z i j) (Z (i-1) (j+1)) (Z (i+1) (j+1)))
  (hnd : ∀ (i : ℤ) (j : ℕ), j + 2 ≤ n → Even (i + j) → Z (i-1) (j+1) ≠ Z (i+1) (j+1))

include h0 hrec hnd in
theorem P_right : ∀ j : ℕ, j + 1 ≤ n → ∀ i : ℤ, Even (i + ((j:ℕ)+1 : ℕ)) →
    P Z i (j+1) = upd (Nat.bodd j) (Z i (j+1) - Z (i+1) j) (P Z (i+1) j) := by
  intro j
  induction j with
  | zero =>
    intro _ i hi
    obtain ⟨k, hk⟩ := hi
    have e1 : i - 1 = 2 * (k - 1 + 1) - 2 := by push_cast at hk; omega
    have hz1 : Z (i-1) 0 = 0 := by
      have : i - 1 = 2 * (k - 1) := by push_cast at hk; omega
      rw [this, h0]
    have hz2 : Z (i+1) 0 = 0 := by
      have : i + 1 = 2 * k := by push_cast at hk; omega
      rw [this, h0]
    simp only [P_succ, Nat.cast_zero, hz1, hz2]
    rfl
  | succ j ih =>
    intro hj i hi
    have hi' : Even ((i - 1) + ((j:ℕ)+1 : ℕ)) := by
      obtain ⟨k, hk⟩ := hi; exact ⟨k - 1, by push_cast at hk ⊢; omega⟩
    have hij : Even (i + (j:ℕ)) := by
      obtain ⟨k, hk⟩ := hi; exact ⟨k - 1, by push_cast at hk ⊢; omega⟩
    have IH := ih (by omega) (i-1) hi'
    rw [P_succ, IH, P_succ]
    simp only [sub_add_cancel, add_sub_cancel_right, Nat.bodd_succ]
    have hb : Z (i - 1) (j + 1) ≠ Z (i + 1) (j + 1) := hnd i j (by omega) hij
    have hr := refl_prod (Z i j) (Z (i-1) (j+1)) (Z (i+1) (j+1)) hb
    rw [← hrec] at hr
    apply upd_quad
    · ring
    · exact hr

include h0 h1 hrec hnd in
theorem P_ker : ∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ i : ℤ, Even (i + j) → ∀ l : ℤ,
    i - j + 1 ≤ 2*l+1 → 2*l+1 ≤ i + j - 1 → Ker (Nat.bodd j) (P Z i j) (y l) := by
  intro j hj1
  induction j, hj1 using Nat.le_induction with
  | base =>
    intro _ i _ l hl1 hl2
    have hi : i = 2*l+1 := by push_cast at hl1 hl2; omega
    have hz : Z (i-1) 0 = 0 := by
      have : i - 1 = 2 * l := by omega
      rw [this, h0]
    rw [show (1:ℕ) = 0 + 1 from rfl, P_succ, hz]
    simp only [Nat.cast_zero, sub_zero, Nat.bodd_zero]
    rw [show P Z (i-1) 0 = Q4.one from rfl, hi, h1]
    exact ker_base (y l)
  | succ j hj ih =>
    intro hjn i hi l hl1 hl2
    obtain ⟨k, hk⟩ := hi
    push_cast at hk hl1 hl2
    have hpar : 2*l+1 ≠ i + j - 1 := by omega
    rcases lt_or_gt_of_ne hpar with h | h
    · -- left neighbour
      rw [P_succ, Nat.bodd_succ]
      apply ker_upd
      exact ih (by omega) (i-1) ⟨k - 1, by omega⟩ l (by omega) (by omega)
    · rw [P_right Z n h0 hrec hnd j hjn i ⟨k, by push_cast; omega⟩, Nat.bodd_succ]
      apply ker_upd
      exact ih (by omega) (i+1) ⟨k, by omega⟩ l (by omega) (by omega)

end

/-! degree and leading coefficient invariants -/

def InvO (k : ℕ) (q : Q4) (p : ℂ) : Prop :=
  q.a.natDegree ≤ k ∧ q.a.coeff k = 1 ∧ q.b.natDegree ≤ k ∧ q.b.coeff k = -p ∧
  q.c.natDegree ≤ k ∧ q.c.coeff k = -cj p ∧ q.d.natDegree ≤ k ∧ q.d.coeff k = 1

def InvE (k : ℕ) (q : Q4) (p : ℂ) : Prop :=
  q.a.natDegree ≤ k+1 ∧ q.a.coeff (k+1) = 1 ∧ q.b.natDegree ≤ k ∧ q.b.coeff k = -p ∧
  q.c.natDegree ≤ k ∧ q.c.coeff k = -cj p ∧ q.d.natDegree ≤ k+1 ∧ q.d.coeff (k+1) = 1

lemma nd_sub {p q : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p - q).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hp hq)
lemma nd_Cmul {p : ℂ[X]} {n : ℕ} (a : ℂ) (hp : p.natDegree ≤ n) : (C a * p).natDegree ≤ n :=
  (natDegree_C_mul_le a p).trans hp
lemma nd_Xmul {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) : (X * p).natDegree ≤ n + 1 := by
  have := natDegree_mul_le (p := X) (q := p)
  have h2 : (X : ℂ[X]).natDegree ≤ 1 := natDegree_X_le
  omega
lemma nd_mono {p : ℂ[X]} {n m : ℕ} (hp : p.natDegree ≤ n) (h : n ≤ m) : p.natDegree ≤ m :=
  hp.trans h
lemma cz {p : ℂ[X]} {n m : ℕ} (hp : p.natDegree ≤ n) (h : n < m) : p.coeff m = 0 :=
  coeff_eq_zero_of_natDegree_lt (by omega)

theorem invO_upd (k : ℕ) (q : Q4) (p e : ℂ) (h : InvO k q p) : InvE k (upd true e q) (p + e) := by
  obtain ⟨ha, ha', hb, hb', hc, hc', hd, hd'⟩ := h
  simp only [InvE, upd]
  refine ⟨nd_sub (nd_Xmul ha) (nd_Cmul _ (nd_mono hc (by omega))), ?_,
    nd_sub hb (nd_Cmul _ hd), ?_, nd_sub hc (nd_Cmul _ ha), ?_,
    nd_sub (nd_Xmul hd) (nd_Cmul _ (nd_mono hb (by omega))), ?_⟩
  · rw [coeff_sub, coeff_X_mul, coeff_C_mul, ha', cz hc (by omega)]; ring
  · rw [coeff_sub, coeff_C_mul, hb', hd']; ring
  · rw [coeff_sub, coeff_C_mul, hc', ha', map_add]; ring
  · rw [coeff_sub, coeff_X_mul, coeff_C_mul, hd', cz hb (by omega)]; ring

theorem invE_upd (k : ℕ) (q : Q4) (p e : ℂ) (h : InvE k q p) :
    InvO (k+1) (upd false e q) (p + e) := by
  obtain ⟨ha, ha', hb, hb', hc, hc', hd, hd'⟩ := h
  simp only [InvO, upd]
  refine ⟨nd_sub ha (nd_Cmul _ (nd_mono hc (by omega))), ?_,
    nd_sub (nd_Xmul hb) (nd_Cmul _ hd), ?_, nd_sub (nd_Xmul hc) (nd_Cmul _ ha), ?_,
    nd_sub hd (nd_Cmul _ (nd_mono hb (by omega))), ?_⟩
  · rw [coeff_sub, coeff_C_mul, ha', cz hc (by omega)]; ring
  · rw [coeff_sub, coeff_X_mul, coeff_C_mul, hb', hd']; ring
  · rw [coeff_sub, coeff_X_mul, coeff_C_mul, hc', ha', map_add]; ring
  · rw [coeff_sub, coeff_C_mul, hd', cz hb (by omega)]; ring

theorem inv_base (y : ℂ) : InvO 0 (upd false y Q4.one) y := by
  simp only [InvO, upd, Q4.one]
  simp

theorem P_inv (Z : ℤ → ℕ → ℂ) (h0 : ∀ i : ℤ, Z (2*i) 0 = 0) : ∀ k : ℕ,
    (∀ i : ℤ, Even (i + ((2*k+1 : ℕ) : ℤ)) → InvO k (P Z i (2*k+1)) (Z i (2*k+1))) ∧
    (∀ i : ℤ, Even (i + ((2*k+2 : ℕ) : ℤ)) → InvE k (P Z i (2*k+2)) (Z i (2*k+2))) := by
  intro k
  induction k with
  | zero =>
    have hO : ∀ i : ℤ, Even (i + ((2*0+1 : ℕ) : ℤ)) → InvO 0 (P Z i (2*0+1)) (Z i (2*0+1)) := by
      intro i hi
      obtain ⟨k, hk⟩ := hi
      have hz : Z (i-1) 0 = 0 := by
        have : i - 1 = 2 * (k - 1) := by push_cast at hk; omega
        rw [this, h0]
      rw [show 2*0+1 = 0+1 from rfl, P_succ, hz]
      simp only [Nat.cast_zero, sub_zero, Nat.bodd_zero]
      exact inv_base _
    refine ⟨hO, ?_⟩
    intro i hi
    rw [show 2*0+2 = (2*0+1)+1 from rfl, P_succ]
    have := invO_upd 0 _ _ (Z i (2*0+1+1) - Z (i-1) (2*0+1))
      (hO (i-1) (by obtain ⟨k, hk⟩ := hi; exact ⟨k-1, by push_cast at hk ⊢; omega⟩))
    simpa using this
  | succ k ih =>
    have hO : ∀ i : ℤ, Even (i + ((2*(k+1)+1 : ℕ) : ℤ)) →
        InvO (k+1) (P Z i (2*(k+1)+1)) (Z i (2*(k+1)+1)) := by
      intro i hi
      rw [show 2*(k+1)+1 = (2*k+2)+1 by ring, P_succ]
      have := invE_upd k _ _ (Z i (2*k+2+1) - Z (i-1) (2*k+2))
        (ih.2 (i-1) (by obtain ⟨m, hm⟩ := hi; exact ⟨m-1, by push_cast at hm ⊢; omega⟩))
      have hb : Nat.bodd (2*k+2) = false := by simp [Nat.bodd_add, Nat.bodd_mul]
      rw [hb]; simpa using this
    refine ⟨hO, ?_⟩
    intro i hi
    rw [show 2*(k+1)+2 = (2*(k+1)+1)+1 by ring, P_succ]
    have := invO_upd (k+1) _ _ (Z i (2*(k+1)+1+1) - Z (i-1) (2*(k+1)+1))
      (hO (i-1) (by obtain ⟨m, hm⟩ := hi; exact ⟨m-1, by push_cast at hm ⊢; omega⟩))
    have hb : Nat.bodd (2*(k+1)+1) = true := by simp [Nat.bodd_add, Nat.bodd_mul]
    rw [hb]; simpa using this

end Recut

open Polynomial Matrix

noncomputable section
namespace Recut

local notation "cj" => (starRingEnd ℂ)

theorem cramer_last {m : ℕ} (M : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (x v : Fin (m+1) → ℂ)
    (h : M *ᵥ x = v) : M.det * x (Fin.last m) = (M.updateCol (Fin.last m) v).det := by
  have h1 : cramer M v = M.det • x := by
    rw [← h, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have h2 := congrFun h1 (Fin.last m)
  rw [cramer_apply] at h2
  rw [h2]; simp

/-- evaluation of a polynomial of degree ≤ k as a finite sum -/
lemma eval_fin (p : ℂ[X]) (k : ℕ) (hp : p.natDegree ≤ k) (t : ℂ) :
    p.eval t = ∑ s ∈ Finset.range (k+1), p.coeff s * t ^ s := by
  rw [eval_eq_sum_range' (n := k+1) (by omega)]

/-- odd rows: columns `Y T^c` (c<k), `T^s` (s ≤ k) -/
def MO (k : ℕ) (Y : Fin (2*k+1) → ℂ) : Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℂ :=
  Matrix.of fun r c => if (c : ℕ) < k then Y r * (Y r * cj (Y r)) ^ (c : ℕ)
    else (Y r * cj (Y r)) ^ ((c : ℕ) - k)

/-- even rows: columns `Y T^c` (c ≤ k), `T^s` (1 ≤ s ≤ k+1) -/
def ME (k : ℕ) (Y : Fin (2*k+1+1) → ℂ) : Matrix (Fin (2*k+1+1)) (Fin (2*k+1+1)) ℂ :=
  Matrix.of fun r c => if (c : ℕ) < k+1 then Y r * (Y r * cj (Y r)) ^ (c : ℕ)
    else (Y r * cj (Y r)) ^ ((c : ℕ) - k)

theorem odd_cramer (k : ℕ) (Y : Fin (2*k+1) → ℂ) (a b : ℂ[X]) (p : ℂ)
    (ha : a.natDegree ≤ k) (ha' : a.coeff k = 1) (hb : b.natDegree ≤ k) (hb' : b.coeff k = -p)
    (hk : ∀ r, Y r * a.eval (Y r * cj (Y r)) + b.eval (Y r * cj (Y r)) = 0) :
    p * (MO k Y).det =
      ((MO k Y).updateCol (Fin.last (2*k)) (fun r => Y r * (Y r * cj (Y r)) ^ k)).det := by
  set x : Fin (2*k+1) → ℂ := fun c => if (c : ℕ) < k then a.coeff c else b.coeff ((c : ℕ) - k)
  have hx : (MO k Y) *ᵥ x = fun r => -(Y r * (Y r * cj (Y r)) ^ k) := by
    funext r
    have e := hk r
    set t := Y r * cj (Y r)
    rw [eval_fin a k ha, eval_fin b k hb, Finset.sum_range_succ, ha', one_mul] at e
    simp only [mulVec, dotProduct, MO, Matrix.of_apply, x]
    rw [Fin.sum_univ_eq_sum_range (fun c => (if c < k then Y r * t ^ c else t ^ (c - k)) *
      (if c < k then a.coeff c else b.coeff (c - k))) (2*k+1)]
    rw [show 2*k+1 = k + (k+1) by ring, Finset.sum_range_add]
    have s1 : ∑ c ∈ Finset.range k, (if c < k then Y r * t ^ c else t ^ (c - k)) *
        (if c < k then a.coeff c else b.coeff (c - k)) = ∑ c ∈ Finset.range k, Y r * (a.coeff c * t ^ c) := by
      apply Finset.sum_congr rfl; intro c hc
      have : c < k := Finset.mem_range.mp hc
      simp [this]; ring
    have s2 : ∑ c ∈ Finset.range (k+1), (if k + c < k then Y r * t ^ (k + c) else t ^ (k + c - k)) *
        (if k + c < k then a.coeff (k + c) else b.coeff (k + c - k)) =
        ∑ c ∈ Finset.range (k+1), b.coeff c * t ^ c := by
      apply Finset.sum_congr rfl; intro c _
      simp; ring
    rw [s1, s2, ← Finset.mul_sum]
    linear_combination e
  have hc := cramer_last (MO k Y) x _ hx
  have hxl : x (Fin.last (2*k)) = -p := by
    simp only [x, Fin.val_last]
    rw [if_neg (by omega), show 2*k - k = k by omega, hb']
  rw [hxl] at hc
  have hneg : (fun r => -(Y r * (Y r * cj (Y r)) ^ k)) = (-1 : ℂ) • (fun r => Y r * (Y r * cj (Y r)) ^ k) := by
    funext r; simp
  rw [hneg, det_updateCol_smul] at hc
  linear_combination -hc

theorem even_cramer (k : ℕ) (Y : Fin (2*k+1+1) → ℂ) (a b : ℂ[X]) (p : ℂ)
    (ha : a.natDegree ≤ k+1) (ha' : a.coeff (k+1) = 1) (hb : b.natDegree ≤ k) (hb' : b.coeff k = -p)
    (hk : ∀ r, Y r * a.eval (Y r * cj (Y r)) + (Y r * cj (Y r)) * b.eval (Y r * cj (Y r)) = 0) :
    p * (ME k Y).det =
      ((ME k Y).updateCol (Fin.last (2*k+1)) (fun r => Y r * (Y r * cj (Y r)) ^ (k+1))).det := by
  set x : Fin (2*k+1+1) → ℂ := fun c => if (c : ℕ) < k+1 then a.coeff c else b.coeff ((c : ℕ) - (k+1))
  have hx : (ME k Y) *ᵥ x = fun r => -(Y r * (Y r * cj (Y r)) ^ (k+1)) := by
    funext r
    have e := hk r
    set t := Y r * cj (Y r)
    rw [eval_fin a (k+1) ha, eval_fin b k hb, Finset.sum_range_succ, ha', one_mul,
      Finset.mul_sum] at e
    simp only [mulVec, dotProduct, ME, Matrix.of_apply, x]
    rw [Fin.sum_univ_eq_sum_range (fun c => (if c < k+1 then Y r * t ^ c else t ^ (c - k)) *
      (if c < k+1 then a.coeff c else b.coeff (c - (k+1)))) (2*k+1+1)]
    rw [show 2*k+1+1 = (k+1) + (k+1) by ring, Finset.sum_range_add]
    have s1 : ∑ c ∈ Finset.range (k+1), (if c < k+1 then Y r * t ^ c else t ^ (c - k)) *
        (if c < k+1 then a.coeff c else b.coeff (c - (k+1))) =
        ∑ c ∈ Finset.range (k+1), Y r * (a.coeff c * t ^ c) := by
      apply Finset.sum_congr rfl; intro c hc
      have : c < k+1 := Finset.mem_range.mp hc
      simp [this]; ring
    have s2 : ∑ c ∈ Finset.range (k+1), (if k + 1 + c < k+1 then Y r * t ^ (k + 1 + c) else t ^ (k + 1 + c - k)) *
        (if k + 1 + c < k+1 then a.coeff (k + 1 + c) else b.coeff (k + 1 + c - (k+1))) =
        ∑ c ∈ Finset.range (k+1), t * (b.coeff c * t ^ c) := by
      apply Finset.sum_congr rfl; intro c _
      simp only [show ¬ (k + 1 + c < k + 1) by omega, if_false, show k + 1 + c - k = c + 1 by omega,
        show k + 1 + c - (k+1) = c by omega]
      ring
    rw [s1, s2, ← Finset.mul_sum]
    linear_combination e
  have hc := cramer_last (ME k Y) x _ hx
  have hxl : x (Fin.last (2*k+1)) = -p := by
    simp only [x, Fin.val_last]
    rw [if_neg (by omega), show 2*k+1 - (k+1) = k by omega, hb']
  rw [hxl] at hc
  have hneg : (fun r => -(Y r * (Y r * cj (Y r)) ^ (k+1))) =
      (-1 : ℂ) • (fun r => Y r * (Y r * cj (Y r)) ^ (k+1)) := by
    funext r; simp
  rw [hneg, det_updateCol_smul] at hc
  linear_combination -hc

end Recut

open Polynomial Matrix

noncomputable section
namespace Recut

local notation "cj" => (starRingEnd ℂ)

section
variable (Z : ℤ → ℕ → ℂ) (y : ℤ → ℂ) (n : ℕ)
  (h0 : ∀ i : ℤ, Z (2*i) 0 = 0) (h1 : ∀ i : ℤ, Z (2*i+1) 1 = y i)
  (hrec : ∀ (i : ℤ) (j : ℕ), Z i (j+2) = refl (Z i j) (Z (i-1) (j+1)) (Z (i+1) (j+1)))
  (hnd : ∀ (i : ℤ) (j : ℕ), j + 2 ≤ n → Even (i + j) → Z (i-1) (j+1) ≠ Z (i+1) (j+1))

include h0 h1 hrec hnd in
/-- Explicit position of every vertex in an odd row `2k+1` (any polygon whose even vertices start at 0):
`Z * det[Y T^c (c<k) | T^s (s≤k)] = det[Y T^c (c<k) | T^s (s<k) | Y T^k]`, where the window `Y` consists
of the `2k+1` odd initial vertices below the vertex and `T = |Y|^2`. -/
theorem vertex_odd (k : ℕ) (hn : 2*k+1 ≤ n) (l0 : ℤ) :
    Z (2*l0 + (2*k+1 : ℕ)) (2*k+1) * (MO k (fun r => y (l0 + r))).det =
      ((MO k (fun r => y (l0 + r))).updateCol (Fin.last (2*k))
        (fun r => y (l0 + r) * (y (l0 + r) * cj (y (l0 + r))) ^ k)).det := by
  set i : ℤ := 2*l0 + (2*k+1 : ℕ)
  have hev : Even (i + ((2*k+1 : ℕ) : ℤ)) := ⟨l0 + (2*k+1 : ℕ), by simp only [i]; ring⟩
  have hinv := (P_inv Z h0 k).1 i hev
  obtain ⟨ha, ha', hb, hb', -, -, -, -⟩ := hinv
  apply odd_cramer k _ (P Z i (2*k+1)).a (P Z i (2*k+1)).b _ ha ha' hb hb'
  intro r
  have hk := P_ker Z y n h0 h1 hrec hnd (2*k+1) (by omega) hn i hev (l0 + r)
    (by simp only [i]; push_cast; omega) (by simp only [i]; have := r.isLt; push_cast; omega)
  have hb2 : Nat.bodd (2*k+1) = true := by simp [Nat.bodd_add, Nat.bodd_mul]
  rw [hb2] at hk
  exact hk.1

include h0 h1 hrec hnd in
/-- Explicit position of every vertex in an even row `2k+2`. -/
theorem vertex_even (k : ℕ) (hn : 2*k+2 ≤ n) (l0 : ℤ) :
    Z (2*l0 + (2*k+2 : ℕ)) (2*k+2) * (ME k (fun r => y (l0 + r))).det =
      ((ME k (fun r => y (l0 + r))).updateCol (Fin.last (2*k+1))
        (fun r => y (l0 + r) * (y (l0 + r) * cj (y (l0 + r))) ^ (k+1))).det := by
  set i : ℤ := 2*l0 + (2*k+2 : ℕ)
  have hev : Even (i + ((2*k+2 : ℕ) : ℤ)) := ⟨l0 + (2*k+2 : ℕ), by simp only [i]; ring⟩
  have hinv := (P_inv Z h0 k).2 i hev
  obtain ⟨ha, ha', hb, hb', -, -, -, -⟩ := hinv
  apply even_cramer k _ (P Z i (2*k+2)).a (P Z i (2*k+2)).b _ ha ha' hb hb'
  intro r
  have hk := P_ker Z y n h0 h1 hrec hnd (2*k+2) (by omega) hn i hev (l0 + r)
    (by simp only [i]; push_cast; omega) (by simp only [i]; have := r.isLt; push_cast; omega)
  have hb2 : Nat.bodd (2*k+2) = false := by simp [Nat.bodd_add, Nat.bodd_mul]
  rw [hb2] at hk
  exact hk.1

end

/-! The recutting lattice exists for any initial data (so the hypotheses are consistent). -/

def Zdef (y : ℤ → ℂ) : ℤ → ℕ → ℂ
  | _, 0 => 0
  | i, 1 => y ((i - 1) / 2)
  | i, j+2 => refl (Zdef y i j) (Zdef y (i-1) (j+1)) (Zdef y (i+1) (j+1))

theorem Zdef_h0 (y : ℤ → ℂ) (i : ℤ) : Zdef y (2*i) 0 = 0 := by simp [Zdef]
theorem Zdef_h1 (y : ℤ → ℂ) (i : ℤ) : Zdef y (2*i+1) 1 = y i := by
  simp only [Zdef]; congr 1; omega
theorem Zdef_hrec (y : ℤ → ℂ) (i : ℤ) (j : ℕ) :
    Zdef y i (j+2) = refl (Zdef y i j) (Zdef y (i-1) (j+1)) (Zdef y (i+1) (j+1)) := by
  simp [Zdef]

/-! Counterexample to the printed even-`m` formula, `m = 2`. -/

/-- the printed formula for `m = 2` (`k = 1`): `(-1)^(k+1) * num / den` -/
def paperEven2 (y0 y1 : ℂ) : ℂ :=
  let r0 := y0 * cj y0
  let r1 := y1 * cj y1
  (-1) ^ (1+1) * (y0 * y1 * (r0 - r1)) / (r0 * y0 - r1 * y1)

theorem even_counterexample :
    let y : ℤ → ℂ := fun l => if Even l then 1 else 2
    Zdef y 2 2 = 3 ∧ Zdef y 0 2 = 3 ∧ paperEven2 1 2 = 6/7 := by
  intro y
  have hy0 : y 0 = 1 := by simp [y]
  have hyn : y (-1) = 2 := by simp [y]
  have hy1 : y 1 = 2 := by simp [y]
  refine ⟨?_, ?_, ?_⟩
  · rw [show Zdef y 2 2 = Zdef y 2 (0+2) from rfl, Zdef_hrec]
    have e1 : Zdef y (2 - 1) (0+1) = 1 := by
      rw [show (2:ℤ) - 1 = 2*0+1 by norm_num, Zdef_h1, hy0]
    have e2 : Zdef y (2 + 1) (0+1) = 2 := by
      rw [show (2:ℤ) + 1 = 2*1+1 by norm_num, Zdef_h1, hy1]
    have e3 : Zdef y 2 0 = 0 := by rw [show (2:ℤ) = 2*1 by norm_num, Zdef_h0]
    rw [e1, e2, e3]; simp [refl, map_ofNat]; norm_num
  · rw [show Zdef y 0 2 = Zdef y 0 (0+2) from rfl, Zdef_hrec]
    have e1 : Zdef y (0 - 1) (0+1) = 2 := by
      rw [show (0:ℤ) - 1 = 2*(-1)+1 by norm_num, Zdef_h1, hyn]
    have e2 : Zdef y (0 + 1) (0+1) = 1 := by
      rw [show (0:ℤ) + 1 = 2*0+1 by norm_num, Zdef_h1, hy0]
    have e3 : Zdef y 0 0 = 0 := by rw [show (0:ℤ) = 2*0 by norm_num, Zdef_h0]
    rw [e1, e2, e3]; simp [refl, map_ofNat]; norm_num
  · simp [paperEven2, map_ofNat]; norm_num

end Recut

open Polynomial Matrix

noncomputable section
namespace Recut

local notation "cj" => (starRingEnd ℂ)

lemma per_eq {m : ℕ} {y : ℤ → ℂ} (hp : ∀ l, y (l + m) = y l) {a b : ℤ}
    (h : a % (m:ℤ) = b % (m:ℤ)) : y a = y b := by
  have hP : Function.Periodic y (m:ℤ) := hp
  have e : a = b + (a / m - b / m) * (m:ℤ) := by
    have ha := Int.mul_ediv_add_emod a m; have hb := Int.mul_ediv_add_emod b m
    linear_combination -ha + hb + h
  rw [e]; simpa using (hP.int_mul (a / m - b / m)) b

/-- the window of `m` consecutive initial vertices of a periodic sequence is a cyclic
rearrangement of `y 0, …, y (m-1)` -/
lemma window_perm {m : ℕ} [NeZero m] {y : ℤ → ℂ} (hp : ∀ l, y (l + m) = y l) (l0 : ℤ) :
    ∃ σ : Equiv.Perm (Fin m), ∀ r : Fin m, y (l0 + r) = y ((σ r : ℕ) : ℤ) := by
  have hm : (0:ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  let c : Fin m := ⟨(l0 % (m:ℤ)).toNat, by
    have := Int.emod_lt_of_pos l0 hm; have := Int.emod_nonneg l0 hm.ne'; omega⟩
  refine ⟨Equiv.addRight c, fun r => per_eq hp ?_⟩
  simp only [Equiv.coe_addRight, Fin.val_add, c]
  have h1 := Int.emod_nonneg l0 hm.ne'
  push_cast [Int.toNat_of_nonneg h1]
  rw [Int.emod_emod_of_dvd _ (dvd_refl _), Int.add_emod_emod, add_comm]

section
variable (Z : ℤ → ℕ → ℂ) (y : ℤ → ℂ)
  (h0 : ∀ i : ℤ, Z (2*i) 0 = 0) (h1 : ∀ i : ℤ, Z (2*i+1) 1 = y i)
  (hrec : ∀ (i : ℤ) (j : ℕ), Z i (j+2) = refl (Z i j) (Z (i-1) (j+1)) (Z (i+1) (j+1)))

include h0 h1 hrec in
/-- **Odd closed polygons** (the conjecture for odd `m = 2k+1`, determinant form): if the odd initial
vertices are `m`-periodic and recutting can be applied `m-1` times, then every vertex of row `m` satisfies
`Z * det[y T^c (c<k) | T^s (s≤k)] = det[y T^c (c<k) | T^s (s<k) | y T^k]`, rows `y_0 … y_{m-1}`. -/
theorem closed_odd (k : ℕ) (hp : ∀ l, y (l + (2*k+1 : ℕ)) = y l)
    (hnd : ∀ (i : ℤ) (j : ℕ), j + 2 ≤ 2*k+1 → Even (i + j) → Z (i-1) (j+1) ≠ Z (i+1) (j+1))
    (l0 : ℤ) :
    Z (2*l0 + (2*k+1 : ℕ)) (2*k+1) * (MO k (fun r => y r)).det =
      ((MO k (fun r => y r)).updateCol (Fin.last (2*k))
        (fun r => y r * (y r * cj (y r)) ^ k)).det := by
  obtain ⟨σ, hσ⟩ := window_perm hp l0
  have hv := vertex_odd Z y (2*k+1) h0 h1 hrec hnd k le_rfl l0
  have e1 : MO k (fun r => y (l0 + r)) = (MO k (fun r => y r)).submatrix σ id := by
    ext r c; simp [MO, hσ r]
  have e2 : (MO k (fun r => y (l0 + r))).updateCol (Fin.last (2*k))
      (fun r => y (l0 + r) * (y (l0 + r) * cj (y (l0 + r))) ^ k) =
      ((MO k (fun r => y r)).updateCol (Fin.last (2*k))
        (fun r => y r * (y r * cj (y r)) ^ k)).submatrix σ id := by
    ext r c; by_cases hc : c = Fin.last (2*k) <;> simp [MO, hσ r, updateCol_apply, hc]
  rw [e2, e1, det_permute, det_permute] at hv
  have hs : ((Equiv.Perm.sign σ : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  apply mul_left_cancel₀ hs; linear_combination hv

include h0 h1 hrec in
/-- The same for even `m = 2k+2` (the corrected even formula). -/
theorem closed_even (k : ℕ) (hp : ∀ l, y (l + (2*k+2 : ℕ)) = y l)
    (hnd : ∀ (i : ℤ) (j : ℕ), j + 2 ≤ 2*k+2 → Even (i + j) → Z (i-1) (j+1) ≠ Z (i+1) (j+1))
    (l0 : ℤ) :
    Z (2*l0 + (2*k+2 : ℕ)) (2*k+2) * (ME k (fun r => y r)).det =
      ((ME k (fun r => y r)).updateCol (Fin.last (2*k+1))
        (fun r => y r * (y r * cj (y r)) ^ (k+1))).det := by
  have hp' : ∀ l, y (l + (2*k+1+1 : ℕ)) = y l := hp
  obtain ⟨σ, hσ⟩ := window_perm hp' l0
  have hv := vertex_even Z y (2*k+2) h0 h1 hrec hnd k le_rfl l0
  have e1 : ME k (fun r => y (l0 + r)) = (ME k (fun r => y r)).submatrix σ id := by
    ext r c; simp [ME, hσ r]
  have e2 : (ME k (fun r => y (l0 + r))).updateCol (Fin.last (2*k+1))
      (fun r => y (l0 + r) * (y (l0 + r) * cj (y (l0 + r))) ^ (k+1)) =
      ((ME k (fun r => y r)).updateCol (Fin.last (2*k+1))
        (fun r => y r * (y r * cj (y r)) ^ (k+1))).submatrix σ id := by
    ext r c; by_cases hc : c = Fin.last (2*k+1) <;> simp [ME, hσ r, updateCol_apply, hc]
  rw [e2, e1, det_permute, det_permute] at hv
  have hs : ((Equiv.Perm.sign σ : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  apply mul_left_cancel₀ hs; linear_combination hv
end

end Recut

open Matrix Finset Equiv

noncomputable section
namespace Lap

variable {n a b : ℕ} (hab : a + b = n)

lemma card_compl' (hab : a + b = n) {S : Finset (Fin n)} (hS : S.card = a) : Sᶜ.card = b := by
  rw [card_compl, Fintype.card_fin]; omega

/-- the standard splitting `Fin a ⊕ Fin b ≃ Fin n` -/
def e0 : Fin a ⊕ Fin b ≃ Fin n := finSumFinEquiv.trans (finCongr hab)

/-- the splitting that lists `S` first (in order), then its complement (in order) -/
def eS (S : Finset (Fin n)) (hS : S.card = a) : Fin a ⊕ Fin b ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (S.orderEmbOfFin hS) (Sᶜ.orderEmbOfFin (card_compl' hab hS))) (by
    constructor
    · rintro (i|i) (j|j) h
      · simpa using h
      · have h1 := S.orderEmbOfFin_mem hS i
        have h2 := Sᶜ.orderEmbOfFin_mem (card_compl' hab hS) j
        simp only [Sum.elim_inl, Sum.elim_inr] at h; rw [h] at h1; exact absurd h1 (mem_compl.1 h2)
      · have h1 := S.orderEmbOfFin_mem hS j
        have h2 := Sᶜ.orderEmbOfFin_mem (card_compl' hab hS) i
        simp only [Sum.elim_inl, Sum.elim_inr] at h; rw [h] at h2; exact absurd h1 (mem_compl.1 h2)
      · simpa using h
    · intro r
      by_cases hr : r ∈ S
      · have : r ∈ Set.range (S.orderEmbOfFin hS) := by rw [range_orderEmbOfFin]; exact hr
        obtain ⟨i, hi⟩ := this; exact ⟨Sum.inl i, hi⟩
      · have : r ∈ Set.range (Sᶜ.orderEmbOfFin (card_compl' hab hS)) := by
          rw [range_orderEmbOfFin]; simpa using hr
        obtain ⟨i, hi⟩ := this; exact ⟨Sum.inr i, hi⟩)

@[simp] lemma eS_inl (S : Finset (Fin n)) (hS : S.card = a) (i : Fin a) :
    eS hab S hS (Sum.inl i) = S.orderEmbOfFin hS i := rfl
@[simp] lemma eS_inr (S : Finset (Fin n)) (hS : S.card = a) (i : Fin b) :
    eS hab S hS (Sum.inr i) = Sᶜ.orderEmbOfFin (card_compl' hab hS) i := rfl

/-- the shuffle permutation of `S` -/
def pS (S : Finset (Fin n)) (hS : S.card = a) : Perm (Fin n) := (e0 hab).symm.trans (eS hab S hS)

lemma sign_sq (σ : Perm (Fin n)) : ((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign σ : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

lemma det_sub (S C : Finset (Fin n)) (hS : S.card = a) (hC : C.card = a) (M : Matrix (Fin n) (Fin n) ℂ) :
    M.det = ((Perm.sign (pS hab S hS) : ℤ) : ℂ) * ((Perm.sign (pS hab C hC) : ℤ) : ℂ) *
      (M.submatrix (eS hab S hS) (eS hab C hC)).det := by
  have e : M.submatrix (eS hab S hS) (eS hab C hC) =
      ((M.submatrix (pS hab S hS) id).submatrix id (pS hab C hC)).submatrix (e0 hab) (e0 hab) := by
    ext u v; simp [pS]
  rw [e, det_submatrix_equiv_self, det_permute', det_permute]
  have h1 := sign_sq (pS hab S hS); have h2 := sign_sq (pS hab C hC)
  linear_combination (-(M.det) * ((Perm.sign (pS hab C hC) : ℤ) : ℂ) * ((Perm.sign (pS hab C hC) : ℤ) : ℂ)) * h1
    - M.det * h2

/-- **Generalized Laplace expansion** for a matrix whose columns in `C` carry a row factor `y r`. -/
theorem laplace (y : Fin n → ℂ) (A B : Fin n → Fin n → ℂ) (C : Finset (Fin n)) (hC : C.card = a) :
    (Matrix.of fun r c => if c ∈ C then y r * A r c else B r c).det =
      ∑ S : Finset (Fin n), if hS : S.card = a then
        (∏ r ∈ S, y r) * (((Perm.sign (pS hab S hS) : ℤ) : ℂ) * ((Perm.sign (pS hab C hC) : ℤ) : ℂ)) *
        (Matrix.of fun i j : Fin a => A (S.orderEmbOfFin hS i) (C.orderEmbOfFin hC j)).det *
        (Matrix.of fun i j : Fin b => B (Sᶜ.orderEmbOfFin (card_compl' hab hS) i)
            (Cᶜ.orderEmbOfFin (card_compl' hab hC) j)).det
      else 0 := by
  classical
  set RA : Fin n → Fin n → ℂ := fun r c => if c ∈ C then A r c else 0
  set RB : Fin n → Fin n → ℂ := fun r c => if c ∈ C then 0 else B r c
  have hM : (Matrix.of fun r c => if c ∈ C then y r * A r c else B r c) =
      (fun r => y r • RA r) + RB := by
    ext r c; by_cases h : c ∈ C <;> simp [RA, RB, h]
  rw [hM]
  show detRowAlternating _ = _
  rw [AlternatingMap.map_add_univ]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  have hpw : S.piecewise (fun r => y r • RA r) RB =
      S.piecewise (fun r => y r • (S.piecewise RA RB) r) (S.piecewise RA RB) := by
    funext r; by_cases h : r ∈ S <;> simp [h]
  have hh : (detRowAlternating : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ)
      (S.piecewise (fun r => y r • (S.piecewise RA RB) r) (S.piecewise RA RB)) =
      (∏ r ∈ S, y r) • (detRowAlternating : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ) (S.piecewise RA RB) :=
    (detRowAlternating : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ).toMultilinearMap.map_piecewise_smul _ _ _
  rw [hpw, hh, smul_eq_mul]
  change (∏ r ∈ S, y r) * (Matrix.of (S.piecewise RA RB)).det = _
  split_ifs with hS
  · rw [det_sub hab S C hS hC (Matrix.of (S.piecewise RA RB))]
    have hblk : (Matrix.of (S.piecewise RA RB)).submatrix (eS hab S hS) (eS hab C hC) =
        Matrix.fromBlocks
          (Matrix.of fun i j : Fin a => A (S.orderEmbOfFin hS i) (C.orderEmbOfFin hC j)) 0 0
          (Matrix.of fun i j : Fin b => B (Sᶜ.orderEmbOfFin (card_compl' hab hS) i)
            (Cᶜ.orderEmbOfFin (card_compl' hab hC) j)) := by
      ext (i|i) (j|j)
      · simp [RA, Finset.piecewise_eq_of_mem _ _ _ (S.orderEmbOfFin_mem hS i), C.orderEmbOfFin_mem hC j]
      · have := Cᶜ.orderEmbOfFin_mem (card_compl' hab hC) j
        rw [mem_compl] at this
        simp [RA, Finset.piecewise_eq_of_mem _ _ _ (S.orderEmbOfFin_mem hS i), this]
      · have := Sᶜ.orderEmbOfFin_mem (card_compl' hab hS) i
        rw [mem_compl] at this
        simp [RB, Finset.piecewise_eq_of_notMem _ _ _ this, C.orderEmbOfFin_mem hC j]
      · have := Sᶜ.orderEmbOfFin_mem (card_compl' hab hS) i
        have h2 := Cᶜ.orderEmbOfFin_mem (card_compl' hab hC) j
        rw [mem_compl] at this h2
        simp [RB, Finset.piecewise_eq_of_notMem _ _ _ this, h2]
    rw [hblk, det_fromBlocks_zero₂₁]; ring
  · -- wrong cardinality: every Leibniz term vanishes
    rw [det_apply', Finset.sum_eq_zero, mul_zero]
    intro σ _
    by_contra hne
    have hprod : ∏ i, (Matrix.of (S.piecewise RA RB)) (σ i) i ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hne; exact hne rfl
    rw [Finset.prod_ne_zero_iff] at hprod
    have key : ∀ i, (σ i ∈ S ↔ i ∈ C) := by
      intro i
      have hi := hprod i (mem_univ _)
      by_cases h1 : σ i ∈ S <;> by_cases h2 : i ∈ C <;> simp_all [RA, RB]
    apply hS
    have : S = C.map σ.toEmbedding := by
      ext r; simp only [mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hr; exact ⟨σ.symm r, (key _).1 (by simpa using hr), by simp⟩
      · rintro ⟨i, hi, rfl⟩; exact (key i).2 hi
    rw [this, card_map, hC]

end Lap

open Matrix Finset Equiv

noncomputable section
namespace Lap

variable {n a b : ℕ} (hab : a + b = n)

include hab in
/-- the initial segment `{0, …, a-1}` -/
def S0 : Finset (Fin n) := (univ : Finset (Fin a)).map (Fin.castLEEmb (by omega))

lemma mem_S0 (r : Fin n) : r ∈ S0 hab ↔ (r : ℕ) < a := by
  simp only [S0, mem_map, mem_univ, true_and, Fin.castLEEmb_apply]
  constructor
  · rintro ⟨i, rfl⟩; simp
  · intro h; exact ⟨⟨r, h⟩, by ext; simp⟩

lemma card_S0 : (S0 hab).card = a := by simp [S0]

lemma f_S0 (i : Fin a) : (S0 hab).orderEmbOfFin (card_S0 hab) i = Fin.castLE (by omega) i := by
  have := orderEmbOfFin_unique (card_S0 hab) (f := Fin.castLE (by omega))
    (fun x => by rw [mem_S0]; simp) (Fin.strictMono_castLE _)
  rw [← this]

lemma g_S0 (j : Fin b) : (S0 hab)ᶜ.orderEmbOfFin (card_compl' hab (card_S0 hab)) j = ⟨a + j, by omega⟩ := by
  have := orderEmbOfFin_unique (card_compl' hab (card_S0 hab)) (f := fun j : Fin b => (⟨a + j, by omega⟩ : Fin n))
    (fun x => by rw [mem_compl, mem_S0]; simp) (fun x y h => by rw [Fin.lt_def] at h ⊢; dsimp only; omega)
  rw [← this]

lemma pS0 : pS hab (S0 hab) (card_S0 hab) = 1 := by
  ext u
  simp only [pS, Perm.coe_one, id_eq, Equiv.trans_apply]
  set w := (e0 hab).symm u with hw
  have : u = e0 hab w := by simp [hw]
  rw [this]
  rcases w with i | j
  · simp [f_S0, e0]
  · simp [g_S0, e0]

lemma swap_lt_of_ne_s {u s z1 z2 : Fin n} (hus : (s : ℕ) = u + 1) (h : z1 < z2) (h1 : z1 ≠ s) (h2 : z2 ≠ s) :
    swap u s z1 < swap u s z2 := by
  have hne : u ≠ s := by intro e; rw [e] at hus; omega
  rw [Fin.lt_def] at h
  by_cases a1 : z1 = u
  · subst a1
    rw [swap_apply_left, swap_apply_of_ne_of_ne (by intro e; subst e; omega) h2, Fin.lt_def]
    have : (z2 : ℕ) ≠ s := fun e => h2 (Fin.ext e)
    omega
  · by_cases a2 : z2 = u
    · subst a2
      rw [swap_apply_left, swap_apply_of_ne_of_ne a1 h1, Fin.lt_def]; omega
    · rw [swap_apply_of_ne_of_ne a1 h1, swap_apply_of_ne_of_ne a2 h2, Fin.lt_def]; exact h

lemma swap_lt_of_ne_u {u s z1 z2 : Fin n} (hus : (s : ℕ) = u + 1) (h : z1 < z2) (h1 : z1 ≠ u) (h2 : z2 ≠ u) :
    swap u s z1 < swap u s z2 := by
  rw [Fin.lt_def] at h
  by_cases a1 : z1 = s
  · subst a1
    rw [swap_apply_right, swap_apply_of_ne_of_ne h2 (by intro e; subst e; omega), Fin.lt_def]
    omega
  · by_cases a2 : z2 = s
    · subst a2
      rw [swap_apply_right, swap_apply_of_ne_of_ne h1 a1, Fin.lt_def]
      have : (z1 : ℕ) ≠ u := fun e => h1 (Fin.ext e)
      omega
    · rw [swap_apply_of_ne_of_ne h1 a1, swap_apply_of_ne_of_ne h2 a2, Fin.lt_def]; exact h

/-- moving one element of `S` down by one step changes the shuffle by a transposition -/
lemma pS_step (S : Finset (Fin n)) (hS : S.card = a) (u s : Fin n) (hus : (s : ℕ) = u + 1)
    (hs : s ∈ S) (hu : u ∉ S) (hS' : (insert u (S.erase s)).card = a) :
    pS hab S hS = (pS hab (insert u (S.erase s)) hS').trans (swap u s) := by
  set S' := insert u (S.erase s)
  have hsS' : s ∉ S' := by
    simp only [S', mem_insert, mem_erase, not_or, not_and]
    exact ⟨by intro e; rw [e] at hus; omega, fun h _ => h rfl⟩
  have huS' : u ∈ S' := mem_insert_self _ _
  have hf : ∀ i, S.orderEmbOfFin hS i = swap u s (S'.orderEmbOfFin hS' i) := by
    intro i
    have := orderEmbOfFin_unique hS (f := fun i => swap u s (S'.orderEmbOfFin hS' i))
      (fun x => by
        have hx := S'.orderEmbOfFin_mem hS' x
        by_cases e : S'.orderEmbOfFin hS' x = u
        · rw [e, swap_apply_left]; exact hs
        · have hx' : S'.orderEmbOfFin hS' x ∈ S.erase s := by
            rcases mem_insert.1 hx with h | h
            · exact absurd h e
            · exact h
          rw [swap_apply_of_ne_of_ne e (ne_of_mem_erase hx')]; exact mem_of_mem_erase hx')
      (fun x y h => swap_lt_of_ne_s hus ((S'.orderEmbOfFin hS').strictMono h)
        (fun e => hsS' (e ▸ S'.orderEmbOfFin_mem hS' x)) (fun e => hsS' (e ▸ S'.orderEmbOfFin_mem hS' y)))
    rw [← this]
  have hg : ∀ i, Sᶜ.orderEmbOfFin (card_compl' hab hS) i =
      swap u s (S'ᶜ.orderEmbOfFin (card_compl' hab hS') i) := by
    intro i
    have := orderEmbOfFin_unique (card_compl' hab hS)
      (f := fun i => swap u s (S'ᶜ.orderEmbOfFin (card_compl' hab hS') i))
      (fun x => by
        have hx := mem_compl.1 (S'ᶜ.orderEmbOfFin_mem (card_compl' hab hS') x)
        rw [mem_compl]
        by_cases e : S'ᶜ.orderEmbOfFin (card_compl' hab hS') x = s
        · rw [e, swap_apply_right]; exact hu
        · have e2 : S'ᶜ.orderEmbOfFin (card_compl' hab hS') x ≠ u := fun e2 => hx (e2 ▸ huS')
          rw [swap_apply_of_ne_of_ne e2 e]
          intro hm; exact hx (mem_insert_of_mem (mem_erase.2 ⟨e, hm⟩)))
      (fun x y h => swap_lt_of_ne_u hus ((S'ᶜ.orderEmbOfFin _).strictMono h)
        (fun e => mem_compl.1 (S'ᶜ.orderEmbOfFin_mem (card_compl' hab hS') x) (e ▸ huS'))
        (fun e => mem_compl.1 (S'ᶜ.orderEmbOfFin_mem (card_compl' hab hS') y) (e ▸ huS')))
    rw [← this]
  ext v
  simp only [pS, Equiv.trans_apply]
  rcases (e0 hab).symm v with i | i
  · exact congrArg Fin.val (hf i)
  · exact congrArg Fin.val (hg i)

lemma exists_step (S : Finset (Fin n)) (hS : S.card = a) (hne : S ≠ S0 hab) :
    ∃ u s : Fin n, (s : ℕ) = u + 1 ∧ s ∈ S ∧ u ∉ S := by
  have hx : ∃ x ∈ S, a ≤ (x : ℕ) := by
    by_contra h; push Not at h
    apply hne
    apply eq_of_subset_of_card_le (fun x hx => (mem_S0 hab x).2 (h x hx))
    rw [card_S0, hS]
  obtain ⟨x, hxS, hxa⟩ := hx
  set T := univ.filter (fun z : Fin n => z ≤ x ∧ z ∉ S)
  have hT : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hsub : Iic x ⊆ S := by
      intro z hz
      by_contra hzS
      have : z ∈ T := by simp [T, hzS, mem_Iic.1 hz]
      rw [h] at this; simp at this
    have := card_le_card hsub
    rw [Fin.card_Iic] at this; omega
  set u := T.max' hT
  have huT : u ∈ T := max'_mem _ _
  simp only [T, mem_filter, mem_univ, true_and] at huT
  have hux : u < x := lt_of_le_of_ne huT.1 (fun e => huT.2 (e ▸ hxS))
  refine ⟨u, ⟨u + 1, by omega⟩, rfl, ?_, huT.2⟩
  by_contra hs
  have hmem : (⟨u + 1, by omega⟩ : Fin n) ∈ T := by
    simp only [T, mem_filter, mem_univ, true_and]
    exact ⟨by rw [Fin.le_def]; simp; rw [Fin.lt_def] at hux; omega, hs⟩
  have := le_max' T _ hmem
  rw [Fin.le_def] at this; dsimp only at this; omega

/-- **sign of the shuffle**: `sign (pS S) = (-1)^(∑ S + C(a,2))` -/
theorem sign_pS : ∀ (N : ℕ) (S : Finset (Fin n)) (hS : S.card = a), ∑ s ∈ S, (s : ℕ) = N →
    ((Perm.sign (pS hab S hS) : ℤ) : ℂ) = (-1) ^ (N + a.choose 2) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S hS hN
  by_cases h0 : S = S0 hab
  · subst h0
    have hsum : ∑ s ∈ S0 hab, (s : ℕ) = a.choose 2 := by
      simp only [S0, sum_map, Fin.castLEEmb_apply, Fin.coe_castLE]
      rw [Fin.sum_univ_eq_sum_range (fun i => i) a, sum_range_id, Nat.choose_two_right]
    rw [pS0, ← hN, hsum, ← two_mul, pow_mul]; simp
  · obtain ⟨u, s, hus, hs, hu⟩ := exists_step hab S hS h0
    have hS' : (insert u (S.erase s)).card = a := by
      rw [card_insert_of_notMem (fun h => hu (mem_of_mem_erase h)), card_erase_of_mem hs, hS]
      have : 0 < a := hS ▸ card_pos.2 ⟨s, hs⟩
      omega
    have hsum : ∑ z ∈ insert u (S.erase s), (z : ℕ) + 1 = N := by
      rw [sum_insert (fun h => hu (mem_of_mem_erase h)), ← hN, ← add_sum_erase _ _ hs]; omega
    rw [pS_step hab S hS u s hus hs hu hS', Perm.sign_trans,
      Perm.sign_swap (fun e => by rw [e] at hus; omega), Units.val_mul, Int.cast_mul,
      ih _ (by omega) _ hS' rfl]
    rw [← hsum]; push_cast; ring

end Lap

open Matrix Finset Equiv

noncomputable section
namespace Lap

/-- `∏_{i,j ∈ I, i<j} (t_i - t_j)`, as printed in the paper -/
def vdm {m : ℕ} (t : Fin m → ℂ) (I : Finset (Fin m)) : ℂ := ∏ i ∈ I, ∏ j ∈ I with i < j, (t i - t j)

lemma sum_card_Ioi (a : ℕ) : ∑ i : Fin a, (Ioi i).card = a.choose 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => a - 1 - i) a, sum_range_reflect (fun i => i) a,
    sum_range_id, Nat.choose_two_right]

lemma vdm_eq {m a : ℕ} (t : Fin m → ℂ) (S : Finset (Fin m)) (h : S.card = a) :
    vdm t S = (-1) ^ (a.choose 2) * (vandermonde (fun i => t (S.orderEmbOfFin h i))).det := by
  rw [det_vandermonde]
  set f := S.orderEmbOfFin h
  have hS : S = univ.map f.toEmbedding := (map_orderEmbOfFin_univ S h).symm
  have hfil : ∀ i, S.filter (fun j => f i < j) = (Ioi i).map f.toEmbedding := by
    intro i; rw [hS, filter_map]; congr 1; ext j; simp [f.lt_iff_lt]
  unfold vdm
  conv_lhs => rw [hS]
  rw [prod_map]
  simp only [RelEmbedding.coe_toEmbedding]
  rw [← hS]
  simp_rw [hfil, prod_map, RelEmbedding.coe_toEmbedding]
  have : ∀ i : Fin a, ∏ j ∈ Ioi i, (t (f i) - t (f j)) = (-1) ^ (Ioi i).card * ∏ j ∈ Ioi i, (t (f j) - t (f i)) := by
    intro i; rw [← prod_const, ← prod_mul_distrib]; congr 1; ext j; ring
  simp_rw [this]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum_card_Ioi]

lemma neg_one_sq_pow (e : ℕ) : ((-1 : ℂ) ^ e) * (-1) ^ e = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

variable {n a b : ℕ} (hab : a + b = n)

/-- Laplace expansion for the matrices of the problem: the `C` columns are `y_r t_r^j`, the others
`t_r^(q+j)`. -/
theorem laplace_vdm (y t : Fin n → ℂ) (q : ℕ) (A B : Fin n → Fin n → ℂ) (C : Finset (Fin n)) (hC : C.card = a)
    (hA : ∀ r (j : Fin a), A r (C.orderEmbOfFin hC j) = t r ^ (j : ℕ))
    (hB : ∀ r (j : Fin b), B r (Cᶜ.orderEmbOfFin (card_compl' hab hC) j) = t r ^ (q + j)) :
    (Matrix.of fun r c => if c ∈ C then y r * A r c else B r c).det =
      ((Perm.sign (pS hab C hC) : ℤ) : ℂ) * (-1) ^ (b.choose 2) *
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard a, (∏ i ∈ S, (-1) ^ (i : ℕ)) * (∏ i ∈ S, y i) * (∏ i ∈ Sᶜ, t i ^ q) *
        vdm t S * vdm t Sᶜ := by
  rw [laplace hab y A B C hC, mul_sum, powersetCard_eq_filter, powerset_univ, sum_filter]
  refine sum_congr rfl (fun S _ => ?_)
  split_ifs with hS
  · have e1 : (Matrix.of fun i j : Fin a => A (S.orderEmbOfFin hS i) (C.orderEmbOfFin hC j)) =
        vandermonde (fun i => t (S.orderEmbOfFin hS i)) := by
      ext i j; simp [hA, vandermonde_apply]
    have e2 : (Matrix.of fun i j : Fin b => B (Sᶜ.orderEmbOfFin (card_compl' hab hS) i)
        (Cᶜ.orderEmbOfFin (card_compl' hab hC) j)) =
        Matrix.of fun i j => t (Sᶜ.orderEmbOfFin (card_compl' hab hS) i) ^ q *
          vandermonde (fun i => t (Sᶜ.orderEmbOfFin (card_compl' hab hS) i)) i j := by
      ext i j; simp [hB, vandermonde_apply, pow_add]
    rw [e1, e2, det_mul_column]
    have v1 := vdm_eq t S hS
    have v2 := vdm_eq t Sᶜ (card_compl' hab hS)
    have hp : ∏ i, t (Sᶜ.orderEmbOfFin (card_compl' hab hS) i) ^ q = ∏ i ∈ Sᶜ, t i ^ q := by
      conv_rhs => rw [← map_orderEmbOfFin_univ Sᶜ (card_compl' hab hS), prod_map]
      rfl
    rw [hp, sign_pS hab _ S hS rfl, prod_pow_eq_pow_sum, v1, v2]
    have s1 := neg_one_sq_pow (a.choose 2); have s2 := neg_one_sq_pow (b.choose 2)
    rw [pow_add]
    have h2 : ∀ e : ℕ, (-1:ℂ) ^ (e * 2) = 1 := fun e => by rw [mul_comm, pow_mul]; simp
    ring_nf
    simp only [h2, mul_one]
  · rfl

end Lap

open Matrix Finset Equiv

noncomputable section
namespace Lap

variable {n a b : ℕ}

/-- columns `{0,…,a-1} ∪ {n-1}` -/
def C1 (hab : a + (b+1) = n) : Finset (Fin n) := insert ⟨n-1, by omega⟩ (S0 hab)

lemma notMem_last (hab : a + (b+1) = n) : (⟨n-1, by omega⟩ : Fin n) ∉ S0 hab := by
  rw [mem_S0]; dsimp only; omega

lemma card_C1 (hab : a + (b+1) = n) : (C1 hab).card = a + 1 := by
  rw [C1, card_insert_of_notMem (notMem_last hab), card_S0]

lemma f_C1 (hab : a + (b+1) = n) (j : Fin (a+1)) :
    (C1 hab).orderEmbOfFin (card_C1 hab) j =
      if h : (j : ℕ) < a then (⟨j, by omega⟩ : Fin n) else ⟨n-1, by omega⟩ := by
  have := orderEmbOfFin_unique (card_C1 hab)
    (f := fun j : Fin (a+1) => if h : (j : ℕ) < a then (⟨j, by omega⟩ : Fin n) else ⟨n-1, by omega⟩)
    (fun x => by
      split_ifs with h
      · exact mem_insert_of_mem ((mem_S0 hab _).2 h)
      · exact mem_insert_self _ _)
    (fun x y hxy => by
      rw [Fin.lt_def] at hxy
      have := y.isLt
      dsimp only; split_ifs with h1 h2 h2 <;> rw [Fin.lt_def] <;> dsimp only <;> omega)
  rw [← this]

lemma hab1 (hab : a + (b+1) = n) : (a+1) + b = n := by omega

lemma g_C1 (hab : a + (b+1) = n) (j : Fin b) :
    (C1 hab)ᶜ.orderEmbOfFin (card_compl' (hab1 hab) (card_C1 hab)) j = ⟨a + j, by omega⟩ := by
  have := orderEmbOfFin_unique (card_compl' (hab1 hab) (card_C1 hab))
    (f := fun j : Fin b => (⟨a + j, by omega⟩ : Fin n))
    (fun x => by
      rw [mem_compl, C1, mem_insert, mem_S0, not_or]
      refine ⟨fun e => ?_, by dsimp only; omega⟩
      have := congrArg Fin.val e; dsimp only at this; omega)
    (fun x y h => by rw [Fin.lt_def] at h ⊢; dsimp only; omega)
  rw [← this]

lemma sum_S0 (hab : a + b = n) : ∑ s ∈ S0 hab, (s : ℕ) = a.choose 2 := by
  simp only [S0, sum_map, Fin.castLEEmb_apply, Fin.coe_castLE]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) a, sum_range_id, Nat.choose_two_right]

lemma sum_C1 (hab : a + (b+1) = n) : ∑ s ∈ C1 hab, (s : ℕ) = a.choose 2 + (n - 1) := by
  rw [C1, sum_insert (notMem_last hab), sum_S0]; ring

lemma prod_neg_one_compl {m : ℕ} (S : Finset (Fin m)) :
    ∏ i ∈ S, (-1 : ℂ) ^ (i : ℕ) = (-1) ^ (m.choose 2) * ∏ i ∈ Sᶜ, (-1) ^ (i : ℕ) := by
  have h := prod_mul_prod_compl S (fun i : Fin m => (-1 : ℂ) ^ (i : ℕ))
  have hu : ∏ i : Fin m, (-1 : ℂ) ^ (i : ℕ) = (-1) ^ (m.choose 2) := by
    rw [prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i) m, sum_range_id,
      ← Nat.choose_two_right]
  rw [hu] at h
  have h2 : (∏ i ∈ Sᶜ, (-1 : ℂ) ^ (i : ℕ)) * ∏ i ∈ Sᶜ, (-1 : ℂ) ^ (i : ℕ) = 1 := by
    rw [← prod_mul_distrib]; simp [← pow_add, ← two_mul, pow_mul]
  rw [← h]; linear_combination (-(∏ i ∈ S, (-1 : ℂ) ^ (i : ℕ))) * h2

lemma sum_powersetCard_compl {m j l : ℕ} (h : j + l = m) (F : Finset (Fin m) → ℂ) :
    ∑ S ∈ (univ : Finset (Fin m)).powersetCard j, F S = ∑ I ∈ (univ : Finset (Fin m)).powersetCard l, F Iᶜ := by
  apply sum_nbij' (fun S => Sᶜ) (fun I => Iᶜ)
  · intro S hS; simp only [mem_coe, mem_powersetCard, subset_univ, true_and] at hS ⊢
    rw [card_compl, Fintype.card_fin]; omega
  · intro S hS; simp only [mem_coe, mem_powersetCard, subset_univ, true_and] at hS ⊢
    rw [card_compl, Fintype.card_fin]; omega
  · intro S _; simp
  · intro S _; simp
  · intro S _; simp

end Lap

open Matrix Finset Equiv Lap

noncomputable section
namespace Recut

local notation "cj" => (starRingEnd ℂ)

/-- `ϱ_i^2 = |y_i|^2` -/
def rho2 {m : ℕ} (Y : Fin m → ℂ) (i : Fin m) : ℂ := ((‖Y i‖ ^ 2 : ℝ) : ℂ)

lemma hT {m : ℕ} (Y : Fin m → ℂ) (r : Fin m) : Y r * cj (Y r) = rho2 Y r := by
  rw [Complex.mul_conj, rho2, Complex.normSq_eq_norm_sq]

/-! The paper's sums, exactly as printed (Conjecture 7.8), and the corrected even denominator. -/

/-- odd `m = 2k+1`, numerator -/
def numOdd (k : ℕ) (Y : Fin (2*k+1) → ℂ) : ℂ :=
  ∑ I ∈ (univ : Finset (Fin (2*k+1))).powersetCard k,
    (∏ i ∈ I, (-1 : ℂ) ^ (i : ℕ)) * (∏ i ∈ Iᶜ, Y i) * vdm (rho2 Y) I * vdm (rho2 Y) Iᶜ
/-- odd `m = 2k+1`, denominator -/
def denOdd (k : ℕ) (Y : Fin (2*k+1) → ℂ) : ℂ :=
  ∑ I ∈ (univ : Finset (Fin (2*k+1))).powersetCard k,
    (∏ i ∈ I, (-1 : ℂ) ^ (i : ℕ)) * (∏ i ∈ I, Y i) * vdm (rho2 Y) I * vdm (rho2 Y) Iᶜ
/-- even `m = 2k'` with `k' = k+1`, numerator (sum over `I_{k'-1}`) -/
def numEven (k : ℕ) (Y : Fin (2*k+1+1) → ℂ) : ℂ :=
  ∑ I ∈ (univ : Finset (Fin (2*k+1+1))).powersetCard k,
    (∏ i ∈ I, ((-1 : ℂ) ^ (i : ℕ) * rho2 Y i)) * (∏ i ∈ Iᶜ, Y i) * vdm (rho2 Y) I * vdm (rho2 Y) Iᶜ
/-- even, denominator AS PRINTED (sum over `I_{k'}`, with `∏_{i ∈ I} y_i`) -/
def denEvenPrinted (k : ℕ) (Y : Fin (2*k+1+1) → ℂ) : ℂ :=
  ∑ I ∈ (univ : Finset (Fin (2*k+1+1))).powersetCard (k+1),
    (∏ i ∈ I, ((-1 : ℂ) ^ (i : ℕ) * rho2 Y i)) * (∏ i ∈ I, Y i) * vdm (rho2 Y) I * vdm (rho2 Y) Iᶜ
/-- even, CORRECTED denominator: `∏_{i ∉ I} y_i` instead of `∏_{i ∈ I} y_i` -/
def denEven (k : ℕ) (Y : Fin (2*k+1+1) → ℂ) : ℂ :=
  ∑ I ∈ (univ : Finset (Fin (2*k+1+1))).powersetCard (k+1),
    (∏ i ∈ I, ((-1 : ℂ) ^ (i : ℕ) * rho2 Y i)) * (∏ i ∈ Iᶜ, Y i) * vdm (rho2 Y) I * vdm (rho2 Y) Iᶜ

lemma choose_succ_two (n : ℕ) : (n+1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring

lemma choose_odd_two (k : ℕ) : (2*k+1).choose 2 = 2*k*k + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1+1)+1 by ring, choose_succ_two, choose_succ_two, ih]; ring

lemma neg_one_pow_two_mul (e x : ℕ) : (-1 : ℂ) ^ (e + 2 * x) = (-1) ^ e := by
  rw [pow_add, pow_mul]; simp

/-! Determinant evaluations -/

lemma det_MO (k : ℕ) (Y : Fin (2*k+1) → ℂ) :
    (MO k Y).det = (-1) ^ ((k+1).choose 2) * denOdd k Y := by
  have hab : k + (k+1) = 2*k+1 := by omega
  have hM : MO k Y = Matrix.of fun r c => if c ∈ S0 hab then Y r * (rho2 Y r ^ (c : ℕ))
      else rho2 Y r ^ ((c : ℕ) - k) := by
    ext r c; simp [MO, mem_S0, hT]
  rw [hM, laplace_vdm hab Y (rho2 Y) 0 (fun r c => rho2 Y r ^ (c : ℕ)) (fun r c => rho2 Y r ^ ((c : ℕ) - k))
    (S0 hab) (card_S0 hab) (fun r j => by simp [f_S0]) (fun r j => by simp [g_S0]), pS0]
  simp [denOdd]

lemma det_MOupd (k : ℕ) (Y : Fin (2*k+1) → ℂ) :
    ((MO k Y).updateCol (Fin.last (2*k)) (fun r => Y r * (Y r * cj (Y r)) ^ k)).det =
      (-1) ^ (k.choose 2 + 2*k + (k+1).choose 2) * (-1) ^ (k.choose 2) * (-1) ^ ((2*k+1).choose 2) *
        numOdd k Y := by
  have hab : k + (k+1) = 2*k+1 := by omega
  have hl : (⟨2*k+1-1, by omega⟩ : Fin (2*k+1)) = Fin.last (2*k) := by ext; simp
  have hM : (MO k Y).updateCol (Fin.last (2*k)) (fun r => Y r * (Y r * cj (Y r)) ^ k) =
      Matrix.of fun r c => if c ∈ C1 hab then Y r * (if (c : ℕ) = 2*k then rho2 Y r ^ k else rho2 Y r ^ (c : ℕ))
      else rho2 Y r ^ ((c : ℕ) - k) := by
    ext r c
    rw [updateCol_apply]
    by_cases hc : c = Fin.last (2*k)
    · subst hc
      have hmemL : Fin.last (2*k) ∈ C1 hab := by rw [C1, hl]; exact mem_insert_self _ _
      simp [hmemL, hT]
    · have hc' : (c : ℕ) ≠ 2*k := fun e => hc (Fin.ext (by simpa using e))
      have hmem : c ∈ C1 hab ↔ (c : ℕ) < k := by
        rw [C1, mem_insert, mem_S0, hl]; simp [hc]
      simp only [hc, if_false, MO, of_apply, hmem, hc', hT]
  rw [hM, laplace_vdm (hab1 hab) Y (rho2 Y) 0
    (fun r c => if (c : ℕ) = 2*k then rho2 Y r ^ k else rho2 Y r ^ (c : ℕ)) (fun r c => rho2 Y r ^ ((c : ℕ) - k))
    (C1 hab) (card_C1 hab)
    (fun r j => by
      rw [f_C1]
      by_cases h1 : (j : ℕ) < k
      · simp [h1, show (j : ℕ) ≠ 2*k by omega]
      · have : (j : ℕ) = k := by omega
        simp [h1, this])
    (fun r j => by rw [g_C1]; simp)]
  rw [sign_pS (hab1 hab) _ (C1 hab) (card_C1 hab) (sum_C1 hab)]
  rw [sum_powersetCard_compl (show k + 1 + k = 2*k+1 by omega)]
  unfold numOdd
  rw [mul_sum, mul_sum]
  refine sum_congr rfl (fun I _ => ?_)
  rw [prod_neg_one_compl Iᶜ, compl_compl]
  simp only [pow_zero, prod_const_one, mul_one]
  have : 2*k+1-1 = 2*k := by omega
  rw [this]; ring

lemma det_ME (k : ℕ) (Y : Fin (2*k+1+1) → ℂ) :
    (ME k Y).det = (-1) ^ ((k+1).choose 2) * (-1) ^ ((2*k+1+1).choose 2) * denEven k Y := by
  have hab : (k+1) + (k+1) = 2*k+1+1 := by omega
  have hM : ME k Y = Matrix.of fun r c => if c ∈ S0 hab then Y r * (rho2 Y r ^ (c : ℕ))
      else rho2 Y r ^ ((c : ℕ) - k) := by
    ext r c; simp [ME, mem_S0, hT]
  rw [hM, laplace_vdm hab Y (rho2 Y) 1 (fun r c => rho2 Y r ^ (c : ℕ)) (fun r c => rho2 Y r ^ ((c : ℕ) - k))
    (S0 hab) (card_S0 hab) (fun r j => by simp [f_S0])
    (fun r j => by rw [g_S0]; dsimp only; congr 1; omega), pS0]
  rw [sum_powersetCard_compl (show k + 1 + (k + 1) = 2*k+1+1 by omega)]
  unfold denEven
  rw [mul_sum, mul_sum]
  refine sum_congr rfl (fun I _ => ?_)
  rw [prod_neg_one_compl Iᶜ, compl_compl, prod_mul_distrib]
  simp only [pow_one, Units.val_one, Int.cast_one, Perm.sign_one]
  ring

lemma det_MEupd (k : ℕ) (Y : Fin (2*k+1+1) → ℂ) :
    ((ME k Y).updateCol (Fin.last (2*k+1)) (fun r => Y r * (Y r * cj (Y r)) ^ (k+1))).det =
      (-1) ^ ((k+1).choose 2 + (2*k+1) + (k+2).choose 2) * (-1) ^ (k.choose 2) *
        (-1) ^ ((2*k+1+1).choose 2) * numEven k Y := by
  have hab : (k+1) + (k+1) = 2*k+1+1 := by omega
  have hl : (⟨2*k+1+1-1, by omega⟩ : Fin (2*k+1+1)) = Fin.last (2*k+1) := by ext; simp
  have hM : (ME k Y).updateCol (Fin.last (2*k+1)) (fun r => Y r * (Y r * cj (Y r)) ^ (k+1)) =
      Matrix.of fun r c => if c ∈ C1 hab then
        Y r * (if (c : ℕ) = 2*k+1 then rho2 Y r ^ (k+1) else rho2 Y r ^ (c : ℕ))
      else rho2 Y r ^ ((c : ℕ) - k) := by
    ext r c
    rw [updateCol_apply]
    by_cases hc : c = Fin.last (2*k+1)
    · subst hc
      have hmemL : Fin.last (2*k+1) ∈ C1 hab := by rw [C1, hl]; exact mem_insert_self _ _
      simp [hmemL, hT]
    · have hc' : (c : ℕ) ≠ 2*k+1 := fun e => hc (Fin.ext (by simpa using e))
      have hmem : c ∈ C1 hab ↔ (c : ℕ) < k+1 := by
        rw [C1, mem_insert, mem_S0, hl]; simp [hc]
      simp only [hc, if_false, ME, of_apply, hmem, hc', hT]
  rw [hM, laplace_vdm (hab1 hab) Y (rho2 Y) 1
    (fun r c => if (c : ℕ) = 2*k+1 then rho2 Y r ^ (k+1) else rho2 Y r ^ (c : ℕ))
    (fun r c => rho2 Y r ^ ((c : ℕ) - k))
    (C1 hab) (card_C1 hab)
    (fun r j => by
      rw [f_C1]
      by_cases h1 : (j : ℕ) < k + 1
      · simp [h1, show (j : ℕ) ≠ 2*k+1 by omega]
      · have : (j : ℕ) = k + 1 := by omega
        simp [h1, this])
    (fun r j => by rw [g_C1]; dsimp only; congr 1; omega)]
  rw [sign_pS (hab1 hab) _ (C1 hab) (card_C1 hab) (sum_C1 hab)]
  rw [sum_powersetCard_compl (show k + 1 + 1 + k = 2*k+1+1 by omega)]
  unfold numEven
  rw [mul_sum, mul_sum]
  refine sum_congr rfl (fun I _ => ?_)
  rw [prod_neg_one_compl Iᶜ, compl_compl, prod_mul_distrib]
  simp only [pow_one]
  have : 2*k+1+1-1 = 2*k+1 := by omega
  rw [this]; ring

end Recut

open Matrix Finset Equiv Lap

noncomputable section
namespace Recut

local notation "cj" => (starRingEnd ℂ)

lemma sq_one (e : ℕ) : ((-1 : ℂ) ^ e) * (-1) ^ e = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

section
variable (Z : ℤ → ℕ → ℂ) (y : ℤ → ℂ)
  (h0 : ∀ i : ℤ, Z (2*i) 0 = 0) (h1 : ∀ i : ℤ, Z (2*i+1) 1 = y i)
  (hrec : ∀ (i : ℤ) (j : ℕ), Z i (j+2) = refl (Z i j) (Z (i-1) (j+1)) (Z (i+1) (j+1)))

include h0 h1 hrec in
/-- **Conjecture conj:recutsing, odd `m = 2k+1`, exactly as printed** (product form): for an `m`-closed
polygon recutting lattice with `z̃_{2i,0} = 0`, `y_i = z̃_{2i+1,1}`, on which recutting can be applied
`m-1` times, every vertex `z̃_{i,m}` of row `m` satisfies `z̃_{i,m} · den = (-1)^k · num`. -/
theorem conj_odd (k : ℕ) (hp : ∀ l, y (l + (2*k+1 : ℕ)) = y l)
    (hnd : ∀ (i : ℤ) (j : ℕ), j + 2 ≤ 2*k+1 → Even (i + j) → Z (i-1) (j+1) ≠ Z (i+1) (j+1))
    (l0 : ℤ) :
    Z (2*l0 + (2*k+1 : ℕ)) (2*k+1) * denOdd k (fun r => y r) = (-1) ^ k * numOdd k (fun r => y r) := by
  have h := closed_odd Z y h0 h1 hrec k hp hnd l0
  rw [det_MO, det_MOupd] at h
  have e : (-1 : ℂ) ^ (k.choose 2 + 2*k + (k+1).choose 2) * (-1) ^ (k.choose 2) * (-1) ^ ((2*k+1).choose 2) =
      (-1) ^ ((k+1).choose 2) * (-1) ^ k := by
    rw [← pow_add, ← pow_add, ← pow_add, choose_succ_two, choose_odd_two]
    rw [show k.choose 2 + 2*k + (k.choose 2 + k) + k.choose 2 + (2*k*k + k) =
      (k.choose 2 + k + k) + 2 * (k.choose 2 + k*k + k) by ring, neg_one_pow_two_mul]
  rw [e] at h
  have s := sq_one ((k+1).choose 2)
  linear_combination ((-1 : ℂ) ^ ((k+1).choose 2)) * h
    - (Z (2*l0 + (2*k+1 : ℕ)) (2*k+1) * denOdd k (fun r => y r) - (-1) ^ k * numOdd k (fun r => y r)) * s

include h0 h1 hrec in
/-- the printed ratio form, odd `m`, when the denominator is nonzero -/
theorem conj_odd_ratio (k : ℕ) (hp : ∀ l, y (l + (2*k+1 : ℕ)) = y l)
    (hnd : ∀ (i : ℤ) (j : ℕ), j + 2 ≤ 2*k+1 → Even (i + j) → Z (i-1) (j+1) ≠ Z (i+1) (j+1))
    (hden : denOdd k (fun r => y r) ≠ 0) (l0 : ℤ) :
    Z (2*l0 + (2*k+1 : ℕ)) (2*k+1) = (-1) ^ k * numOdd k (fun r => y r) / denOdd k (fun r => y r) := by
  rw [eq_div_iff hden]; exact conj_odd Z y h0 h1 hrec k hp hnd l0

include h0 h1 hrec in
/-- **Corrected even case**, `m = 2k' = 2k+2`: `z̃_{i,m} · den' = num`, where `num` is the printed
numerator and `den'` is the printed denominator with `∏_{i∈I} y_i` replaced by `∏_{i∉I} y_i`
(and no sign `(-1)^{k'+1}` in front). -/
theorem conj_even_corrected (k : ℕ) (hp : ∀ l, y (l + (2*k+2 : ℕ)) = y l)
    (hnd : ∀ (i : ℤ) (j : ℕ), j + 2 ≤ 2*k+2 → Even (i + j) → Z (i-1) (j+1) ≠ Z (i+1) (j+1))
    (l0 : ℤ) :
    Z (2*l0 + (2*k+2 : ℕ)) (2*k+2) * denEven k (fun r => y r) = numEven k (fun r => y r) := by
  have h := closed_even Z y h0 h1 hrec k hp hnd l0
  rw [det_ME, det_MEupd] at h
  have e : (-1 : ℂ) ^ ((k+1).choose 2 + (2*k+1) + (k+2).choose 2) * (-1) ^ (k.choose 2) =
      (-1) ^ ((k+1).choose 2) := by
    rw [← pow_add, choose_succ_two (k+1), choose_succ_two]
    rw [show k.choose 2 + k + (2*k+1) + (k.choose 2 + k + (k+1)) + k.choose 2 =
      (k.choose 2 + k) + 2 * (k.choose 2 + 2*k + 1) by ring, neg_one_pow_two_mul]
  rw [e] at h
  have s1 := sq_one ((k+1).choose 2)
  have s2 := sq_one ((2*k+1+1).choose 2)
  set c1 := (-1 : ℂ) ^ ((k+1).choose 2)
  set c2 := (-1 : ℂ) ^ ((2*k+1+1).choose 2)
  linear_combination c1 * c2 * h
    - (Z (2*l0 + (2*k+2 : ℕ)) (2*k+2) * denEven k (fun r => y r)) * c2 * c2 * s1
    - (Z (2*l0 + (2*k+2 : ℕ)) (2*k+2) * denEven k (fun r => y r)) * s2
    + numEven k (fun r => y r) * c2 * c2 * s1 + numEven k (fun r => y r) * s2

include h0 h1 hrec in
theorem conj_even_corrected_ratio (k : ℕ) (hp : ∀ l, y (l + (2*k+2 : ℕ)) = y l)
    (hnd : ∀ (i : ℤ) (j : ℕ), j + 2 ≤ 2*k+2 → Even (i + j) → Z (i-1) (j+1) ≠ Z (i+1) (j+1))
    (hden : denEven k (fun r => y r) ≠ 0) (l0 : ℤ) :
    Z (2*l0 + (2*k+2 : ℕ)) (2*k+2) = numEven k (fun r => y r) / denEven k (fun r => y r) := by
  rw [eq_div_iff hden]; exact conj_even_corrected Z y h0 h1 hrec k hp hnd l0
end

/-- **The printed even formula is false**: `m = 2` (`k' = 1`), `y = (1, 2)` (2-closed). Every vertex of
row 2 equals `3`, while the printed formula `(-1)^{k'+1} num / den` gives `6/7`. -/
theorem printed_even_false :
    let y : ℤ → ℂ := fun l => if Even l then 1 else 2
    Zdef y 2 2 = 3 ∧ Zdef y 0 2 = 3 ∧
    (-1) ^ (1 + 1) * numEven 0 (fun r => y r) / denEvenPrinted 0 (fun r => y r) = 6 / 7 ∧
    numEven 0 (fun r => y r) / denEven 0 (fun r => y r) = 3 := by
  intro y
  obtain ⟨e1, e2, -⟩ := even_counterexample
  refine ⟨e1, e2, ?_, ?_⟩
  · have hu : (univ : Finset (Fin 2)) = {0, 1} := by decide
    have hp1 : (univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    have hp0 : (univ : Finset (Fin 2)).powersetCard 0 = {∅} := by decide
    have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    have hce : (∅ : Finset (Fin 2))ᶜ = {0, 1} := by decide
    simp only [numEven, denEvenPrinted, denEven]
    rw [hp0, hp1]
    have f1 : ({0, 1} : Finset (Fin 2)).filter (fun x => 0 < x) = {1} := by decide
    have f2 : ({0, 1} : Finset (Fin 2)).filter (fun x => 1 < x) = ∅ := by decide
    have f3 : ({0} : Finset (Fin 2)).filter (fun x => 0 < x) = ∅ := by decide
    have f4 : ({1} : Finset (Fin 2)).filter (fun x => 1 < x) = ∅ := by decide
    simp [vdm, rho2, y, hc0, hc1, hce, f1, f2, f3, f4]
    norm_num
  · have hu : (univ : Finset (Fin 2)) = {0, 1} := by decide
    have hp1 : (univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    have hp0 : (univ : Finset (Fin 2)).powersetCard 0 = {∅} := by decide
    have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    have hce : (∅ : Finset (Fin 2))ᶜ = {0, 1} := by decide
    simp only [numEven, denEvenPrinted, denEven]
    rw [hp0, hp1]
    have f1 : ({0, 1} : Finset (Fin 2)).filter (fun x => 0 < x) = {1} := by decide
    have f2 : ({0, 1} : Finset (Fin 2)).filter (fun x => 1 < x) = ∅ := by decide
    have f3 : ({0} : Finset (Fin 2)).filter (fun x => 0 < x) = ∅ := by decide
    have f4 : ({1} : Finset (Fin 2)).filter (fun x => 1 < x) = ∅ := by decide
    simp [vdm, rho2, y, hc0, hc1, hce, f1, f2, f3, f4]
    norm_num

end Recut

#print axioms Recut.conj_odd
#print axioms Recut.conj_odd_ratio
#print axioms Recut.conj_even_corrected
#print axioms Recut.conj_even_corrected_ratio
#print axioms Recut.printed_even_false
#print axioms Recut.vertex_odd
#print axioms Recut.vertex_even
