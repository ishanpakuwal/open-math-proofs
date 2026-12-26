import Mathlib

/-!
# The sandpile group of a cycle of cliques
(Tamimi, PhD thesis, University of Essex 2022, Conjecture 4.4.2)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0. Nothing is assumed.
-/

open Finset

namespace Sandpile

/-- Vertices of `Γ(r,n)`, `n = s+2`: `inl e` is the cycle vertex `a_e`, `inr (e,j)` a private vertex of the copy of `K_n`
glued on the edge `a_e a_{e+1}`. -/
abbrev Vtx (r s : ℕ) := Fin r ⊕ (Fin r × Fin s)

/-- the cycle of cliques `Γ(r, s+2)`: vertices are adjacent when they are distinct and lie in a common block -/
def Γ (r s : ℕ) [NeZero r] : SimpleGraph (Vtx r s) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl e, .inl e' => e' = e + 1
    | .inl e, .inr (f, _) => e = f ∨ e = f + 1
    | .inr _, .inl _ => False
    | .inr (f, _), .inr (f', _) => f = f'

variable {k m : ℕ}

/-! ### Sums around the cycle -/

lemma shift (g : Fin (k+3) → ℤ) : ∑ e, g (e-1) = ∑ e, g e := Equiv.sum_comp (Equiv.subRight 1) g
lemma shift' (g : Fin (k+3) → ℤ) : ∑ e, g (e+1) = ∑ e, g e := Equiv.sum_comp (Equiv.addRight 1) g

lemma wshift (g : Fin (k+3) → ℤ) : ∑ e : Fin (k+3), (e.val:ℤ) * g (e-1) = ∑ e : Fin (k+3), ((e.val:ℤ)+1) * g e - (k+3) * g (Fin.last _) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun e : Fin (k+3) => ((e.val:ℤ)+1) * g e)]
  have : ∀ i : Fin (k+2), i.succ - 1 = i.castSucc := fun i => by rw [sub_eq_iff_eq_add, Fin.coeSucc_eq_succ]
  simp only [this, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero]
  push_cast; ring

lemma wshift' (g : Fin (k+3) → ℤ) : ∑ e : Fin (k+3), (e.val:ℤ) * g (e+1) = ∑ e : Fin (k+3), ((e.val:ℤ)-1) * g e + (k+3) * g 0 := by
  have := wshift (fun e => g (e+1))
  simp only [sub_add_cancel, Fin.last_add_one] at this
  have h2 : ∑ e : Fin (k+3), ((e.val:ℤ)+1) * g (e+1) = ∑ e : Fin (k+3), (e.val:ℤ) * g (e+1) + ∑ e, g e := by
    rw [← shift' g, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have h3 : ∑ e : Fin (k+3), ((e.val:ℤ)-1) * g e = ∑ e : Fin (k+3), (e.val:ℤ) * g e - ∑ e, g e := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [h2] at this; rw [h3]; linarith

/-! ### The Laplacian -/

noncomputable instance decΓ : DecidableRel (Γ (k+3) (m+1)).Adj := Classical.decRel _

/-- the Laplacian matrix of `Γ(k+3, m+3)` over the integers -/
noncomputable def L (k m : ℕ) : Matrix (Vtx (k+3) (m+1)) (Vtx (k+3) (m+1)) ℤ := (Γ (k+3) (m+1)).lapMatrix ℤ

abbrev X (k m : ℕ) := Vtx (k+3) (m+1) → ℤ

def σ (x : X k m) (e : Fin (k+3)) : ℤ := ∑ j, x (.inr (e, j))
def τ (x : X k m) (e : Fin (k+3)) : ℤ := x (.inl e) + x (.inl (e+1)) + σ x e

lemma sum_two {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (h : a ≠ b) (g : α → ℤ) :
    ∑ e, (if e = a ∨ e = b then g e else 0) = g a + g b := by
  rw [← sum_filter, show (univ.filter fun e => e = a ∨ e = b) = {a, b} by ext; simp, sum_pair h]

lemma ne1 (e : Fin (k+3)) : e ≠ e+1 := by
  intro h; have : (1 : Fin (k+3)) = 0 := by simpa using h
  exact absurd (congrArg Fin.val this) (by simp)
lemma ne2 (e : Fin (k+3)) : e+1 ≠ e-1 := by
  intro h
  have : (1+1 : Fin (k+3)) = 0 := by
    have h2 := eq_sub_iff_add_eq.mp h
    rw [add_assoc] at h2; exact add_eq_left.mp h2
  have := congrArg Fin.val this
  rw [Fin.val_add] at this
  simp [Nat.mod_eq_of_lt (show 1+1 < k+3 by omega)] at this

lemma nbr_inr (y : X k m) (f : Fin (k+3)) (j : Fin (m+1)) :
    ∑ u ∈ (Γ (k+3) (m+1)).neighborFinset (.inr (f, j)), y u = τ y f - y (.inr (f, j)) := by
  rw [SimpleGraph.neighborFinset_eq_filter, sum_filter, Fintype.sum_sum_type]
  have h1 : ∀ e : Fin (k+3), (Γ (k+3) (m+1)).Adj (.inr (f, j)) (.inl e) ↔ e = f ∨ e = f+1 := by
    intro e; simp [Γ, SimpleGraph.fromRel_adj]
  have h2 : ∀ q : Fin (k+3) × Fin (m+1), (if (Γ (k+3) (m+1)).Adj (.inr (f, j)) (.inr q) then y (.inr q) else 0) =
      (if q.1 = f then y (.inr q) else 0) - (if q = (f, j) then y (.inr q) else 0) := by
    rintro ⟨f', j'⟩
    have : (Γ (k+3) (m+1)).Adj (.inr (f, j)) (.inr (f', j')) ↔ f' = f ∧ ¬ (f' = f ∧ j' = j) := by
      simp only [Γ, SimpleGraph.fromRel_adj, ne_eq, Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨a, b⟩
        have : f' = f := by rcases b with b | b; exacts [b.symm, b]
        exact ⟨this, fun c => a ⟨c.1.symm, c.2.symm⟩⟩
      · rintro ⟨a, b⟩; exact ⟨fun c => b ⟨c.1.symm, c.2.symm⟩, Or.inr a⟩
    simp only [this, Prod.mk.injEq]
    by_cases a : f' = f <;> by_cases b : j' = j <;> simp [a, b]
  simp only [h1, h2]
  rw [sum_two (ne1 f), sum_sub_distrib, Fintype.sum_prod_type]
  have h3 : ∑ e : Fin (k+3), ∑ i : Fin (m+1), (if e = f then y (.inr (e, i)) else 0) = σ y f := by
    rw [sum_eq_single f]
    · simp [σ]
    · intro b _ hb; simp [hb]
    · simp
  rw [h3, sum_ite_eq' univ (f, j)]; simp only [mem_univ, if_true, τ]; ring

lemma nbr_inl (y : X k m) (e : Fin (k+3)) :
    ∑ u ∈ (Γ (k+3) (m+1)).neighborFinset (.inl e), y u = τ y e + τ y (e-1) - 2 * y (.inl e) := by
  rw [SimpleGraph.neighborFinset_eq_filter, sum_filter, Fintype.sum_sum_type]
  have h1 : ∀ e' : Fin (k+3), (Γ (k+3) (m+1)).Adj (.inl e) (.inl e') ↔ e' = e+1 ∨ e' = e-1 := by
    intro e'
    simp only [Γ, SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq, eq_sub_iff_add_eq]
    constructor
    · rintro ⟨_, a | a⟩; exacts [Or.inl a, Or.inr a.symm]
    · rintro (a | a)
      · exact ⟨fun h => ne1 e (h.trans a), Or.inl a⟩
      · exact ⟨fun h => ne1 e' (h.symm.trans a.symm), Or.inr a.symm⟩
  have h2 : ∀ (f : Fin (k+3)) (j : Fin (m+1)), (Γ (k+3) (m+1)).Adj (.inl e) (.inr (f, j)) ↔ f = e ∨ f = e-1 := by
    intro f j
    simp only [Γ, SimpleGraph.fromRel_adj, eq_sub_iff_add_eq]
    simp [eq_comm]
  simp only [h1, Fintype.sum_prod_type, h2]
  have h3 : ∀ f : Fin (k+3), ∑ j : Fin (m+1), (if f = e ∨ f = e-1 then y (.inr (f, j)) else 0) = if f = e ∨ f = e-1 then σ y f else 0 := by
    intro f; split_ifs <;> simp [σ]
  have h4 : e ≠ e-1 := fun h => ne1 (e-1) (by rw [sub_add_cancel]; exact h.symm)
  simp only [h3]
  rw [sum_two (ne2 e), sum_two h4]; simp only [τ, sub_add_cancel]; ring

lemma nbr_inr_one (f : Fin (k+3)) (j : Fin (m+1)) : ((Γ (k+3) (m+1)).degree (.inr (f, j)) : ℤ) = m+2 := by
  have := nbr_inr (k := k) (m := m) (fun _ => 1) f j
  simp only [sum_const, τ, σ, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree, card_univ, Fintype.card_fin] at this
  rw [this]; push_cast; ring
lemma nbr_inl_one (e : Fin (k+3)) : ((Γ (k+3) (m+1)).degree (.inl e) : ℤ) = 2*(m+3) - 2 := by
  have := nbr_inl (k := k) (m := m) (fun _ => 1) e
  simp only [sum_const, τ, σ, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree, card_univ, Fintype.card_fin] at this
  rw [this]; push_cast; ring

lemma lap_inr (y : X k m) (f : Fin (k+3)) (j : Fin (m+1)) : (L k m).mulVec y (.inr (f, j)) = (m+3) * y (.inr (f, j)) - τ y f := by
  unfold L; rw [SimpleGraph.lapMatrix_mulVec_apply, nbr_inr, nbr_inr_one]; ring
lemma lap_inl (y : X k m) (e : Fin (k+3)) : (L k m).mulVec y (.inl e) = 2*(m+3) * y (.inl e) - τ y e - τ y (e-1) := by
  unfold L; rw [SimpleGraph.lapMatrix_mulVec_apply, nbr_inl, nbr_inl_one]; ring
lemma lap_σ (y : X k m) (e : Fin (k+3)) : σ ((L k m).mulVec y) e = (m+3) * σ y e - (m+1) * τ y e := by
  unfold σ; simp only [lap_inr]; rw [sum_sub_distrib, ← mul_sum]; simp [σ]

/-! ### The invariants -/

def deg : X k m →ₗ[ℤ] ℤ where
  toFun x := ∑ e, x (.inl e) + ∑ e, σ x e
  map_add' x y := by simp only [σ, Pi.add_apply, sum_add_distrib]; ring
  map_smul' c x := by simp only [σ, Pi.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]; ring

def wt : X k m →ₗ[ℤ] ℤ where
  toFun x := 2 * ∑ e : Fin (k+3), (e.val:ℤ) * x (.inl e) + (2 * ∑ e : Fin (k+3), (e.val:ℤ) * σ x e + ∑ e, σ x e) + 2*(k+3) * x (.inr (Fin.last _, 0))
  map_add' x y := by simp only [σ, Pi.add_apply, sum_add_distrib, mul_add]; ring
  map_smul' c x := by
    have : ∀ g : Fin (k+3) → ℤ, ∑ e : Fin (k+3), (e.val:ℤ) * (c * g e) = c * ∑ e : Fin (k+3), (e.val:ℤ) * g e := fun g => by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    simp only [σ, Pi.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply, this]; ring

def F : X k m →ₗ[ℤ] X k m where
  toFun x := fun v => match v with
    | .inl e => x (.inl e) - x (.inr (e, 0)) - x (.inr (e-1, 0))
    | .inr (e, j) => x (.inr (e, j)) - x (.inr (e, 0))
  map_add' x y := by funext v; rcases v with e | ⟨e, j⟩ <;> simp only [Pi.add_apply] <;> ring
  map_smul' c x := by funext v; rcases v with e | ⟨e, j⟩ <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

lemma F_inl (x : X k m) (e) : F x (.inl e) = x (.inl e) - x (.inr (e, 0)) - x (.inr (e-1, 0)) := rfl
lemma F_inr (x : X k m) (e j) : F x (.inr (e, j)) = x (.inr (e, j)) - x (.inr (e, 0)) := rfl
lemma F_σ (x : X k m) (e) : σ (F x) e = σ x e - (m+1) * x (.inr (e, 0)) := by
  unfold σ; simp only [F_inr]; rw [sum_sub_distrib]; simp

lemma deg_eq (x : X k m) : deg x = ∑ e, F x (.inl e) + ∑ e, σ (F x) e + (m+3) * ∑ e, x (.inr (e, 0)) := by
  have := shift fun e : Fin (k+3) => x (.inr (e, 0))
  simp only [deg, LinearMap.coe_mk, AddHom.coe_mk, F_inl, F_σ, sum_sub_distrib, ← mul_sum, this]; ring

lemma wt_eq (x : X k m) : wt x = 2 * ∑ e : Fin (k+3), (e.val:ℤ) * F x (.inl e) + (2 * ∑ e : Fin (k+3), (e.val:ℤ) * σ (F x) e + ∑ e, σ (F x) e)
    + (m+3) * (2 * ∑ e : Fin (k+3), (e.val:ℤ) * x (.inr (e, 0)) + ∑ e, x (.inr (e, 0))) := by
  have h := wshift fun e : Fin (k+3) => x (.inr (e, 0))
  have h2 : ∑ e : Fin (k+3), ((e.val:ℤ)+1) * x (.inr (e, 0)) = ∑ e : Fin (k+3), (e.val:ℤ) * x (.inr (e, 0)) + ∑ e, x (.inr (e, 0)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have h3 : ∑ e : Fin (k+3), (e.val:ℤ) * ((m+1) * x (.inr (e, 0))) = (m+1) * ∑ e : Fin (k+3), (e.val:ℤ) * x (.inr (e, 0)) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp only [wt, LinearMap.coe_mk, AddHom.coe_mk, F_inl, F_σ, sum_sub_distrib, mul_sub, ← mul_sum, h, h2, h3]; ring

/-- membership in the image of the Laplacian, by congruences -/
def Good (x : X k m) : Prop := deg x = 0 ∧ (2*(k+3)*(m+3) : ℤ) ∣ wt x ∧ ∀ v, (m+3 : ℤ) ∣ F x v

lemma good_of_range (y : X k m) : Good ((L k m).mulVec y) := by
  have s1 : ∑ e, τ y e = 2 * ∑ e, y (.inl e) + ∑ e, σ y e := by
    simp only [τ, sum_add_distrib]; rw [shift' fun e => y (.inl e)]; ring
  have s2 : ∑ e : Fin (k+3), (e.val:ℤ) * τ y e = 2 * ∑ e : Fin (k+3), (e.val:ℤ) * y (.inl e) - ∑ e, y (.inl e) + (k+3) * y (.inl 0) + ∑ e : Fin (k+3), (e.val:ℤ) * σ y e := by
    have h := wshift' fun e => y (.inl e)
    have h3 : ∑ e : Fin (k+3), ((e.val:ℤ)-1) * y (.inl e) = ∑ e : Fin (k+3), (e.val:ℤ) * y (.inl e) - ∑ e, y (.inl e) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    simp only [τ, mul_add, sum_add_distrib, h, h3]; ring
  have c1 : ∀ (c : ℤ) (g : Fin (k+3) → ℤ), ∑ e : Fin (k+3), (e.val:ℤ) * (c * g e) = c * ∑ e : Fin (k+3), (e.val:ℤ) * g e := fun c g => by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [deg, LinearMap.coe_mk, AddHom.coe_mk, lap_inl, lap_σ, sum_sub_distrib, ← mul_sum, shift (τ y), s1]; ring
  · refine ⟨y (.inr (Fin.last _, 0)) - y (.inl 0), ?_⟩
    have h2 : ∑ e : Fin (k+3), ((e.val:ℤ)+1) * τ y e = ∑ e : Fin (k+3), (e.val:ℤ) * τ y e + ∑ e, τ y e := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    simp only [wt, LinearMap.coe_mk, AddHom.coe_mk, lap_inl, lap_inr, lap_σ, mul_sub, sum_sub_distrib, c1, wshift (τ y), h2, s2, ← mul_sum, s1]; ring
  · rintro (e | ⟨e, j⟩)
    · rw [F_inl, lap_inl, lap_inr, lap_inr]; exact ⟨2 * y (.inl e) - y (.inr (e, 0)) - y (.inr (e-1, 0)), by ring⟩
    · rw [F_inr, lap_inr, lap_inr]; exact ⟨y (.inr (e, j)) - y (.inr (e, 0)), by ring⟩

/-! ### Generators and relations -/

open scoped Fin.NatCast in
lemma progression {Q : Type*} [AddCommGroup Q] (U T : Fin (k+3) → Q) (h1 : ∀ e, (2:ℤ) • U (e+1) = T e + T (e+1))
    (h2 : ∀ e, (2:ℤ) • T e = U e + U (e+1)) :
    (∀ e : Fin (k+3), U e = U 0 + (2*(e.val:ℤ)) • (T 0 - U 0) ∧ T e = U 0 + (2*(e.val:ℤ)+1) • (T 0 - U 0)) ∧
    (2*(k+3:ℤ)) • (T 0 - U 0) = 0 := by
  have key : ∀ i : ℕ, U (i : Fin (k+3)) = U 0 + (2*(i:ℤ)) • (T 0 - U 0) ∧ T (i : Fin (k+3)) = U 0 + (2*(i:ℤ)+1) • (T 0 - U 0) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨a, b⟩ := ih
      have c : U ((i+1 : ℕ) : Fin (k+3)) = U 0 + (2*((i+1:ℕ):ℤ)) • (T 0 - U 0) := by
        have := h2 (i : Fin (k+3))
        push_cast
        have e : U ((i : Fin (k+3)) + 1) = (2:ℤ) • T (i : Fin (k+3)) - U i := by rw [this]; abel
        rw [e, a, b]; module
      refine ⟨c, ?_⟩
      have := h1 (i : Fin (k+3))
      have e : T ((i : Fin (k+3)) + 1) = (2:ℤ) • U ((i : Fin (k+3)) + 1) - T i := by rw [this]; abel
      push_cast at c ⊢
      rw [e, c, b]; module
  refine ⟨fun e => by have := key e.val; rwa [Fin.cast_val_eq_self] at this, ?_⟩
  have := (key (k+3)).1
  rw [Fin.natCast_self] at this
  have h := left_eq_add.mp this
  push_cast at h; exact h

lemma range_of_good (x : X k m) (hx : Good x) : x ∈ LinearMap.range (L k m).mulVecLin := by
  obtain ⟨g1, g2, g3⟩ := hx
  let W := LinearMap.range (L k m).mulVecLin
  let π := W.mkQ
  let A : Fin (k+3) → (X k m ⧸ W) := fun e => π (Pi.single (.inl e) 1)
  let P : Fin (k+3) → Fin (m+1) → (X k m ⧸ W) := fun e j => π (Pi.single (.inr (e, j)) 1)
  have ex : ∀ y : X k m, π y = ∑ e, y (.inl e) • A e + ∑ e, ∑ j, y (.inr (e, j)) • P e j := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ π y, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    · refine sum_congr rfl fun e _ => ?_; congr 2; funext v; simp [Pi.single_apply, eq_comm]
    · refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_; congr 2; funext v; simp [Pi.single_apply, eq_comm]
  let T : Fin (k+3) → (X k m ⧸ W) := fun e => A e + A (e+1) + ∑ j, P e j
  have rel : ∀ y : X k m, ∑ e, ((2*(m+3) : ℤ) * y (.inl e)) • A e + ∑ e, ∑ j, ((m+3 : ℤ) * y (.inr (e, j))) • P e j = ∑ e, τ y e • T e := by
    intro y
    have h0 : π ((L k m).mulVec y) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr ⟨y, rfl⟩
    rw [ex] at h0
    simp only [lap_inl, lap_inr, sub_smul, sum_sub_distrib] at h0
    have h1 : ∑ e, τ y (e-1) • A e = ∑ e, τ y e • A (e+1) := by
      have := Equiv.sum_comp (Equiv.addRight (1 : Fin (k+3))) (fun e => τ y (e-1) • A e)
      simp only [Equiv.coe_addRight, add_sub_cancel_right] at this; exact this.symm
    simp only [T, smul_add, sum_add_distrib, smul_sum]
    rw [h1] at h0
    rw [← sub_eq_zero, ← h0]; abel
  have R1 : ∀ e j, (m+3 : ℤ) • P e j = T e := by
    intro e j
    have := rel (Pi.single (.inr (e, j)) 1)
    have t : ∀ f, τ (Pi.single (.inr (e, j)) 1 : X k m) f = if f = e then 1 else 0 := by
      intro f; simp only [τ, σ, Pi.single_apply]; by_cases h : f = e <;> simp [h]
    simp only [t] at this
    simp only [Pi.single_apply, reduceCtorEq, if_false, mul_zero, zero_smul, sum_const_zero, zero_add, Sum.inr.injEq, ite_smul, one_smul,
      sum_ite_eq', mem_univ, if_true, mul_ite, mul_one] at this
    rw [← this, sum_eq_single e, sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have R2 : ∀ e, (2*(m+3) : ℤ) • A (e+1) = T e + T (e+1) := by
    intro e
    have := rel (Pi.single (.inl (e+1)) 1)
    have t : ∀ f, τ (Pi.single (.inl (e+1)) 1 : X k m) f • T f = (if f = e+1 then T f else 0) + (if f = e then T f else 0) := by
      intro f; simp only [τ, σ, Pi.single_apply, Sum.inl.injEq, add_left_inj, reduceCtorEq, if_false, sum_const_zero, add_zero, add_smul, ite_smul, one_smul, zero_smul]
    simp only [t, sum_add_distrib, sum_ite_eq', mem_univ, if_true] at this
    simp only [Pi.single_apply, reduceCtorEq, if_false, mul_zero, zero_smul, sum_const_zero, add_zero, Sum.inl.injEq, mul_ite, mul_one, ite_smul,
      sum_ite_eq', mem_univ, if_true] at this
    rw [this]; abel
  let U : Fin (k+3) → (X k m ⧸ W) := fun e => (m+3 : ℤ) • A e
  obtain ⟨pr, pw⟩ := progression U T (fun e => by rw [← R2]; simp only [U]; module) (by
    intro e
    have h1 : ∑ j : Fin (m+1), (m+3 : ℤ) • P e j = (m+1 : ℤ) • T e := by
      rw [sum_congr rfl fun j _ => R1 e j, sum_const, card_univ, Fintype.card_fin]; module
    have h2 : (m+3 : ℤ) • T e = U e + U (e+1) + (m+1 : ℤ) • T e := by
      simp only [T, U, smul_add, smul_sum]; rw [h1]; simp only [T, smul_add, smul_sum]
    have h3 : (2:ℤ) • T e = (m+3 : ℤ) • T e - (m+1 : ℤ) • T e := by module
    rw [h3, h2]; abel)
  choose d hd using g3
  -- rewrite `π x`
  have s1 : ∀ e, ∑ j, x (.inr (e, j)) • P e j = x (.inr (e, 0)) • (T e - A e - A (e+1)) + (∑ j, d (.inr (e, j))) • T e := by
    intro e
    have : ∀ j, x (.inr (e, j)) • P e j = x (.inr (e, 0)) • P e j + d (.inr (e, j)) • T e := by
      intro j
      have h := hd (.inr (e, j)); rw [F_inr] at h
      rw [show x (.inr (e, j)) = x (.inr (e, 0)) + d (.inr (e, j)) * (m+3) by linarith, add_smul, mul_smul, R1]
    rw [sum_congr rfl fun j _ => this j, sum_add_distrib, ← smul_sum, ← sum_smul]
    congr 2; simp only [T]; abel
  have s2 : ∀ e, x (.inl e) • A e = d (.inl e) • U e + x (.inr (e, 0)) • A e + x (.inr (e-1, 0)) • A e := by
    intro e
    have h := hd (.inl e); rw [F_inl] at h
    rw [show x (.inl e) = d (.inl e) * (m+3) + x (.inr (e, 0)) + x (.inr (e-1, 0)) by linarith, add_smul, add_smul, mul_smul]
  have s3 : ∑ e, x (.inr (e-1, 0)) • A e = ∑ e, x (.inr (e, 0)) • A (e+1) := by
    have := Equiv.sum_comp (Equiv.addRight (1 : Fin (k+3))) (fun e => x (.inr (e-1, 0)) • A e)
    simp only [Equiv.coe_addRight, add_sub_cancel_right] at this; exact this.symm
  have s4 : π x = ∑ e, (d (.inl e) • U e + (x (.inr (e, 0)) + ∑ j, d (.inr (e, j))) • T e) := by
    rw [ex, sum_congr rfl fun e _ => s1 e, sum_congr rfl fun e _ => s2 e]
    simp only [sum_add_distrib, smul_sub, sum_sub_distrib, add_smul]
    rw [s3]; abel
  have hσ : ∀ e, σ (F x) e = (m+3) * ∑ j, d (.inr (e, j)) := by
    intro e; unfold σ; rw [mul_sum]; exact sum_congr rfl fun j _ => hd _
  have hc : ∀ (g : Fin (k+3) → ℤ), ∑ e : Fin (k+3), (e.val:ℤ) * ((m+3) * g e) = (m+3) * ∑ e : Fin (k+3), (e.val:ℤ) * g e := fun g => by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have n0 : (m+3 : ℤ) ≠ 0 := by positivity
  have q1 : ∑ e, (d (.inl e) + (x (.inr (e, 0)) + ∑ j, d (.inr (e, j)))) = 0 := by
    rw [deg_eq] at g1
    simp only [hd (.inl _), hσ, ← mul_sum] at g1
    have : (m+3 : ℤ) * ∑ e, (d (.inl e) + (x (.inr (e, 0)) + ∑ j, d (.inr (e, j)))) = 0 := by
      simp only [sum_add_distrib]; linarith
    exact (mul_eq_zero.mp this).resolve_left n0
  have q2 : (2*(k+3) : ℤ) ∣ ∑ e : Fin (k+3), (2*(e.val:ℤ) * d (.inl e) + (2*(e.val:ℤ)+1) * (x (.inr (e, 0)) + ∑ j, d (.inr (e, j)))) := by
    rw [wt_eq] at g2
    simp only [hd (.inl _), hσ, hc, ← mul_sum] at g2
    apply (mul_dvd_mul_iff_right n0).mp
    convert g2 using 1
    have e1 : ∑ e : Fin (k+3), (2*(e.val:ℤ) * d (.inl e) + (2*(e.val:ℤ)+1) * (x (.inr (e, 0)) + ∑ j, d (.inr (e, j)))) =
        2 * ∑ e : Fin (k+3), (e.val:ℤ) * d (.inl e) + (2 * ∑ e : Fin (k+3), (e.val:ℤ) * ∑ j, d (.inr (e, j)) + ∑ e, ∑ j, d (.inr (e, j)))
        + (2 * ∑ e : Fin (k+3), (e.val:ℤ) * x (.inr (e, 0)) + ∑ e, x (.inr (e, 0))) := by
      simp only [mul_sum (s := (univ : Finset (Fin (k+3)))), ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [e1]; ring
  have : π x = 0 := by
    rw [s4]
    have : ∀ e, d (.inl e) • U e + (x (.inr (e, 0)) + ∑ j, d (.inr (e, j))) • T e =
        (d (.inl e) + (x (.inr (e, 0)) + ∑ j, d (.inr (e, j)))) • U 0 +
        (2*(e.val:ℤ) * d (.inl e) + (2*(e.val:ℤ)+1) * (x (.inr (e, 0)) + ∑ j, d (.inr (e, j)))) • (T 0 - U 0) := by
      intro e
      generalize x (.inr (e, 0)) + ∑ j, d (.inr (e, j)) = c
      rw [(pr e).1, (pr e).2]; module
    rw [sum_congr rfl fun e _ => this e, sum_add_distrib, ← sum_smul, ← sum_smul, q1]
    obtain ⟨c, hc⟩ := q2
    rw [hc, mul_comm, mul_smul, pw]; simp
  exact (Submodule.Quotient.mk_eq_zero W).mp this

/-! ### The group -/

/-- the second dropped coordinate -/
def z (k m : ℕ) : Vtx (k+3) (m+1) := if m = 0 then .inl 1 else .inr (0, Fin.last m)

def R (k m : ℕ) : Finset (Vtx (k+3) (m+1)) := (univ.image fun e => .inr (e, 0)) ∪ {.inl 0, z k m}

lemma z_ne (k m : ℕ) : z k m ≠ .inl 0 := by
  unfold z; split_ifs
  · simp
  · simp

lemma card_R (k m : ℕ) : #(R k m) = k+3+2 := by
  unfold R
  rw [card_union_of_disjoint, card_image_of_injective, card_pair (z_ne k m).symm]
  · simp
  · intro a b h; simpa using h
  · rw [disjoint_left]; intro v hv
    obtain ⟨e, _, rfl⟩ := mem_image.mp hv
    unfold z; split_ifs with h
    · simp
    · simp only [mem_insert, reduceCtorEq, mem_singleton, Sum.inr.injEq, Prod.mk.injEq, false_or, not_and]
      intro _ h2; exact h (by have := congrArg Fin.val h2; simpa using this.symm)

abbrev ι (k m : ℕ) := {v : Vtx (k+3) (m+1) // v ∉ R k m}

lemma card_ι (k m : ℕ) : Fintype.card (ι k m) = (k+3)*(m+1) - 2 := by
  rw [Fintype.card_subtype_compl]
  simp only [Fintype.card_coe, card_R, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega

def Ψ (k m : ℕ) : X k m →+ ℤ × ((ι k m → ZMod (m+3)) × ZMod (2*(k+3)*(m+3))) :=
  AddMonoidHom.mk' (fun x => (deg x, fun v => ((F x v.1 : ℤ) : ZMod (m+3)), ((wt x : ℤ) : ZMod (2*(k+3)*(m+3))))) (by
    intro x y; ext
    · simp
    · simp
    · simp)

lemma two_terms {n : ℤ} {V : Type*} [Fintype V] [DecidableEq V] {a b : V} (h : a ≠ b) (g : V → ℤ) (hg : ∀ v, v ≠ a → v ≠ b → n ∣ g v) :
    n ∣ (∑ v, g v) - (g a + g b) := by
  rw [← sum_pair h, ← sum_sdiff (subset_univ {a, b}), add_sub_cancel_right]
  refine dvd_sum fun v hv => ?_
  simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hv
  exact hg v hv.1 hv.2

def w0 : Vtx (k+3) (m+1) → ℤ
  | .inl e => 2 * e.val
  | .inr (e, _) => 2 * e.val + 1

lemma ker_iff (x : X k m) : Ψ k m x = 0 ↔ Good x := by
  have hm : ((m+3:ℕ):ℤ) = m+3 := by push_cast; ring
  have hw : ((2*(k+3)*(m+3):ℕ):ℤ) = 2*(k+3)*(m+3) := by push_cast; ring
  constructor
  · intro h
    have a : deg x = 0 := congrArg Prod.fst h
    have b : ((wt x : ℤ) : ZMod (2*(k+3)*(m+3))) = 0 := congrArg (fun q => q.2.2) h
    have c : ∀ v : ι k m, ((F x v.1 : ℤ) : ZMod (m+3)) = 0 := fun v => congrFun (congrArg (fun q => q.2.1) h) v
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hw] at b
    have c' : ∀ v, v ≠ .inl 0 → v ≠ z k m → (m+3 : ℤ) ∣ F x v := by
      intro v h1 h2
      by_cases hv : v ∈ R k m
      · simp only [R, mem_union, mem_image, mem_univ, true_and, mem_insert, mem_singleton, h1, h2, or_false] at hv
        obtain ⟨e, rfl⟩ := hv; rw [F_inr, sub_self]; exact dvd_zero _
      · have := c ⟨v, hv⟩; rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, hm] at this
    have e1 : ∑ v, F x v = ∑ e, F x (.inl e) + ∑ e, σ (F x) e := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]; rfl
    have e2 : ∑ v, w0 v * F x v = 2 * ∑ e : Fin (k+3), (e.val:ℤ) * F x (.inl e) + (2 * ∑ e : Fin (k+3), (e.val:ℤ) * σ (F x) e + ∑ e, σ (F x) e) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [w0, σ, mul_sum, ← sum_add_distrib]
      congr 1
      · funext e
        rw [← mul_assoc]; congr 1
        exact sum_congr rfl fun _ _ => by ring
    have t1 := two_terms (z_ne k m).symm (F x) c'
    have t2 := two_terms (z_ne k m).symm (fun v => w0 v * F x v) (fun v a b => (c' v a b).mul_left _)
    rw [e1] at t1; rw [e2] at t2
    have d1 := deg_eq x; rw [a] at d1
    have d2 := wt_eq x
    have b' : (m+3 : ℤ) ∣ wt x := (Dvd.intro_left _ rfl).trans b
    have u1 : (m+3 : ℤ) ∣ F x (.inl 0) + F x (z k m) := by
      have h1 : (m+3 : ℤ) ∣ ∑ e, F x (.inl e) + ∑ e, σ (F x) e := ⟨-∑ e, x (.inr (e, 0)), by linarith⟩
      have := dvd_sub h1 t1; rwa [sub_sub_cancel] at this
    have u2 : (m+3 : ℤ) ∣ w0 (z k m) * F x (z k m) := by
      have h1 := dvd_sub b' (Dvd.intro (2 * ∑ e : Fin (k+3), (e.val:ℤ) * x (.inr (e, 0)) + ∑ e, x (.inr (e, 0))) rfl : (m+3 : ℤ) ∣ _)
      rw [d2, add_sub_cancel_right] at h1
      have := dvd_sub h1 t2; rw [sub_sub_cancel] at this
      simpa [w0] using this
    have u3 : (m+3 : ℤ) ∣ F x (z k m) := by
      by_cases h0 : m = 0
      · subst h0
        have : w0 (z k 0) = 2 := by simp [w0, z]
        rw [this] at u2; push_cast at u2 ⊢; omega
      · have : w0 (z k m) = 1 := by simp [w0, z, h0]
        rwa [this, one_mul] at u2
    refine ⟨a, b, fun v => ?_⟩
    by_cases h1 : v = .inl 0
    · rw [h1]; have := dvd_sub u1 u3; rwa [add_sub_cancel_right] at this
    by_cases h2 : v = z k m
    · rw [h2]; exact u3
    exact c' v h1 h2
  · rintro ⟨a, b, c⟩
    refine Prod.ext a (Prod.ext (funext fun v => ?_) ?_)
    · show ((F x v.1 : ℤ) : ZMod (m+3)) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hm]; exact c _
    · show ((wt x : ℤ) : ZMod (2*(k+3)*(m+3))) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hw]; exact b

lemma surj (k m : ℕ) : Function.Surjective (Ψ k m) := by
  rintro ⟨d, c, φ⟩
  choose l hl using fun v => ZMod.intCast_surjective (c v)
  obtain ⟨w, hw⟩ := ZMod.intCast_surjective φ
  let x0 : X k m := fun v => if h : v ∈ R k m then 0 else l ⟨v, h⟩
  have h0 : ∀ e, x0 (.inr (e, 0)) = 0 := fun e => dif_pos (mem_union_left _ (mem_image_of_mem _ (mem_univ e)))
  have hF : ∀ v : ι k m, F x0 v.1 = l v := by
    rintro ⟨v, hv⟩
    have : x0 v = l ⟨v, hv⟩ := dif_neg hv
    rcases v with e | ⟨e, j⟩
    · rw [F_inl, h0, h0, this]; ring
    · rw [F_inr, h0, this]; ring
  let b : X k m := Pi.single (.inl 0) 1
  let u : X k m := Pi.single (.inr (0, Fin.last m)) 1
  have Fb : ∀ v : ι k m, F b v.1 = 0 := by
    rintro ⟨v, hv⟩
    rcases v with e | ⟨e, j⟩
    · have : e ≠ 0 := fun h => hv (by rw [h]; simp [R])
      simp [F_inl, b, Pi.single_apply, this]
    · simp [F_inr, b, Pi.single_apply]
  have Fu : ∀ v : ι k m, F u v.1 = 0 := by
    rintro ⟨v, hv⟩
    by_cases h0 : m = 0
    · subst h0
      rcases v with e | ⟨e, j⟩
      · have h1 : e ≠ 0 := fun h => hv (by rw [h]; simp [R])
        have h2 : e ≠ 1 := fun h => hv (by rw [h]; simp [R, z])
        have h3 : e - 1 ≠ 0 := sub_ne_zero.mpr h2
        simp [F_inl, u, Pi.single_apply, h1, h3]
      · exact absurd (by rw [show j = 0 from Fin.ext (by omega)]; exact mem_union_left _ (mem_image_of_mem _ (mem_univ e))) hv
    · have hl : (0 : Fin (m+1)) ≠ Fin.last m := fun h => h0 (by have := congrArg Fin.val h; simpa using this.symm)
      rcases v with e | ⟨e, j⟩
      · simp [F_inl, u, Pi.single_apply, hl]
      · have : ¬ (e = 0 ∧ j = Fin.last m) := fun h => hv (by rw [h.1, h.2]; simp [R, z, h0])
        simp [F_inr, u, Pi.single_apply, hl, this]
  have σb : ∀ e, σ b e = 0 := fun e => by simp [σ, b, Pi.single_apply]
  have σu : ∀ e, σ u e = if e = 0 then 1 else 0 := fun e => by
    simp only [σ, u, Pi.single_apply, Sum.inr.injEq, Prod.mk.injEq]; by_cases h : e = 0 <;> simp [h]
  have db : deg b = 1 := by
    simp only [deg, LinearMap.coe_mk, AddHom.coe_mk, σb]; simp [b, Pi.single_apply]
  have du : deg u = 1 := by
    simp only [deg, LinearMap.coe_mk, AddHom.coe_mk, σu]; simp [u, Pi.single_apply]
  have hlast : (Fin.last (k+2) : Fin (k+3)) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
  have wb : wt b = 0 := by
    simp only [wt, LinearMap.coe_mk, AddHom.coe_mk, σb]; simp [b, Pi.single_apply]
  have wu : wt u = 1 := by
    simp only [wt, LinearMap.coe_mk, AddHom.coe_mk, σu]; simp [u, Pi.single_apply, hlast]
  let β := w - wt x0
  let α := d - deg x0 - β
  refine ⟨x0 + β • u + α • b, Prod.ext ?_ (Prod.ext (funext fun v => ?_) ?_)⟩
  · show deg _ = d
    simp only [map_add, map_smul, db, du, smul_eq_mul]; simp only [α]; ring
  · show ((F _ v.1 : ℤ) : ZMod (m+3)) = c v
    rw [map_add, map_add, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, Fu, Fb, smul_zero, add_zero, hF, hl]
  · show ((wt _ : ℤ) : ZMod (2*(k+3)*(m+3))) = φ
    simp only [map_add, map_smul, wb, wu, smul_eq_mul]; rw [← hw]; congr 1; simp only [β]; ring

lemma torsion_iso {Q G : Type*} [AddCommGroup Q] [AddCommGroup G] [Finite G] (e : Q ≃+ ℤ × G) : Nonempty (AddCommGroup.torsion Q ≃+ G) := by
  let f : AddCommGroup.torsion Q →+ G := (AddMonoidHom.snd ℤ G).comp (e.toAddMonoidHom.comp (AddCommGroup.torsion Q).subtype)
  refine ⟨AddEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨q, hq⟩ h
    have h1 : IsOfFinAddOrder (e q).1 := by
      have : IsOfFinAddOrder ((AddMonoidHom.fst ℤ G).comp e.toAddMonoidHom q) := AddMonoidHom.isOfFinAddOrder _ hq
      exact this
    have h2 : (e q).1 = 0 := by
      obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h1
      rw [nsmul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn.ne')
    have h3 : e q = 0 := Prod.ext h2 h
    exact Subtype.ext (e.map_eq_zero_iff.mp h3)
  · intro g
    refine ⟨⟨e.symm (0, g), ?_⟩, ?_⟩
    · have h1 : IsOfFinAddOrder g := isOfFinAddOrder_of_finite g
      have : IsOfFinAddOrder ((e.symm.toAddMonoidHom.comp (AddMonoidHom.inr ℤ G)) g) := AddMonoidHom.isOfFinAddOrder _ h1
      exact this
    · show (e (e.symm (0, g))).2 = g
      rw [e.apply_symm_apply]

/-- **Tamimi's Conjecture 4.4.2.** For `r, n ≥ 3` the sandpile group (the torsion part of the cokernel of the integer
Laplacian) of the cycle of cliques `Γ(r,n)` is `(ℤ/n)^{r(n-2)-2} ⊕ ℤ/(2rn)`. -/
theorem conjecture (r n : ℕ) [NeZero r] (hr : 3 ≤ r) (hn : 3 ≤ n) [DecidableRel (Γ r (n-2)).Adj] :
    Nonempty (AddCommGroup.torsion ((Vtx r (n-2) → ℤ) ⧸ LinearMap.range ((Γ r (n-2)).lapMatrix ℤ).mulVecLin) ≃+
      (Fin (r*(n-2)-2) → ZMod n) × ZMod (2*r*n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k+3 := ⟨r-3, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  haveI : NeZero (2*(k+3)*(m+3)) := ⟨by positivity⟩
  have hker : LinearMap.range (L k m).mulVecLin = LinearMap.ker (Ψ k m).toIntLinearMap := by
    ext x
    rw [LinearMap.mem_ker]
    show _ ↔ Ψ k m x = 0
    rw [ker_iff]
    exact ⟨by rintro ⟨y, rfl⟩; exact good_of_range y, range_of_good x⟩
  have e1 := (Submodule.quotEquivOfEq _ _ hker).trans ((Ψ k m).toIntLinearMap.quotKerEquivOfSurjective (surj k m))
  obtain ⟨e2⟩ := torsion_iso e1.toAddEquiv
  have hc : Fintype.card (ι k m) = Fintype.card (Fin ((k+3)*(m+3-2)-2)) := by rw [card_ι, Fintype.card_fin]; rfl
  let e3 : (ι k m → ZMod (m+3)) ≃+ (Fin ((k+3)*(m+3-2)-2) → ZMod (m+3)) :=
    { Equiv.arrowCongr (Fintype.equivOfCardEq hc) (Equiv.refl _) with map_add' := fun _ _ => rfl }
  have e4 := e2.trans (e3.prodCongr (AddEquiv.refl _))
  unfold L at e4
  have hi := Subsingleton.elim ‹DecidableRel (Γ (k+3) (m+3-2)).Adj› (decΓ : DecidableRel (Γ (k+3) (m+1)).Adj)
  subst hi
  exact ⟨e4⟩

end Sandpile

#print axioms Sandpile.conjecture
