import LT.Core

open Finset BigOperators Classical Matrix

namespace LT

/-- m(t,u;N) = #{A ∈ M₂(ℤ/N) : tr A = t, det A = u} (paper eq. (3)) -/
noncomputable def mcnt (N : ℕ) [NeZero N] (t u : ZMod N) : ℕ :=
  (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod N) => A.trace = t ∧ A.det = u)).card

/-- Q(d;N) = #{(a,b,c) : a² + bc = d} -/
noncomputable def Qcnt (N : ℕ) [NeZero N] (d : ZMod N) : ℕ :=
  (Finset.univ.filter (fun v : ZMod N × ZMod N × ZMod N => v.1 ^ 2 + v.2.1 * v.2.2 = d)).card

lemma mcnt_eq_Qcnt (N : ℕ) [NeZero N] (i2 : ZMod N) (h2 : 2 * i2 = 1) (t u : ZMod N) :
    mcnt N t u = Qcnt N ((t * i2) ^ 2 - u) := by
  unfold mcnt Qcnt
  set s := t * i2 with hs
  have h2s : s + s = t := by rw [hs, ← mul_two, mul_assoc, mul_comm i2, h2, mul_one]
  symm
  refine Finset.card_bij' (fun v _ => !![s + v.1, v.2.1; v.2.2, s - v.1])
    (fun A _ => (A 0 0 - s, A 0 1, A 1 0)) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    constructor
    · rw [Matrix.trace_fin_two]; simp [h2s]
    · rw [Matrix.det_fin_two_of]; linear_combination -hv
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    obtain ⟨ht, hd⟩ := hA
    rw [Matrix.trace_fin_two] at ht
    rw [Matrix.det_fin_two] at hd
    have : A 1 1 = s + s - A 0 0 := by rw [h2s]; linear_combination ht
    rw [this] at hd
    linear_combination -hd
  · intro v _; simp
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    obtain ⟨ht, _⟩ := hA
    rw [Matrix.trace_fin_two] at ht
    ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [← h2s] at ht; linear_combination -ht

end LT

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

instance instNeZeroPow (K : ℕ) : NeZero (p ^ K) := ⟨pow_ne_zero _ hp.out.ne_zero⟩

lemma sum_range_zmodN (N : ℕ) [NeZero N] (F : ZMod N → ℚ) :
    ∑ n ∈ range N, F n = ∑ x : ZMod N, F x := by
  refine Finset.sum_nbij' (s := range N) (t := Finset.univ) (f := fun r : ℕ => F (r : ZMod N))
    (g := F) (fun r => (r : ZMod N)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro r hr; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hr)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro r _; rfl

lemma sum_units_filter (N : ℕ) [NeZero N] (f : ZMod N → ℚ) :
    ∑ u : (ZMod N)ˣ, f u = ∑ x : ZMod N, (if IsUnit x then f x else 0) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun u => (u : ZMod N)) (fun x => if h : IsUnit x then h.unit else 1)
    ?_ ?_ ?_ ?_ ?_
  · intro u _; simp
  · intro x _; exact Finset.mem_univ _
  · intro u _; simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [hx]
  · intro u _; rfl

lemma val_sub_nat {N : ℕ} [NeZero N] {n : ℕ} (hn : n < N) (δ : ZMod N) :
    ((n : ZMod N) - δ).val = sb N n δ.val := by
  have hv : δ.val ≤ n + N := by have := ZMod.val_lt δ; omega
  have : (n : ZMod N) - δ = ((n + N - δ.val : ℕ) : ZMod N) := by
    rw [Nat.cast_sub hv]; push_cast; rw [ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
  rw [this, ZMod.val_natCast]; rfl

lemma isUnit_iff_cast {K : ℕ} (hK : 1 ≤ K) (y : ZMod (p ^ K)) :
    IsUnit y ↔ (ZMod.castHom (dvd_pow_self p (by omega : K ≠ 0)) (ZMod p) y) ≠ 0 := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  conv_lhs => rw [← ZMod.natCast_zmod_val y]
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by omega), ne_eq, ZMod.natCast_eq_zero_iff]

/-- The local count hypothesis (Gekeler; Castryck–Hubrechts), in the recursive form used here. -/
def GekelerHyp (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∀ d : ZMod (p ^ K), (Qcnt (p ^ K) d : ℚ) = (p : ℚ) ^ (2 * K) * rho p K d.val

lemma Ssum_Q {K : ℕ} (hK : 1 ≤ K) (G : GekelerHyp p) (c1 c2 : ZMod (p ^ K)) :
    ∑ u : (ZMod (p ^ K))ˣ, (Qcnt (p ^ K) (c1 - u) : ℚ) * Qcnt (p ^ K) (c2 - u) =
      (p : ℚ) ^ (4 * K) * SX p K (c1 - c2).val
        (ZMod.castHom (dvd_pow_self p (by omega : K ≠ 0)) (ZMod p) c1) := by
  rw [sum_units_filter (p ^ K) (fun x => (Qcnt (p ^ K) (c1 - x) : ℚ) * Qcnt (p ^ K) (c2 - x))]
  rw [show ∑ x : ZMod (p ^ K), (if IsUnit x then (Qcnt (p ^ K) (c1 - x) : ℚ) * Qcnt (p ^ K) (c2 - x)
      else 0) = ∑ x : ZMod (p ^ K), (if IsUnit (c1 - x) then
        (Qcnt (p ^ K) (c1 - (c1 - x)) : ℚ) * Qcnt (p ^ K) (c2 - (c1 - x)) else 0) from
    (Fintype.sum_equiv (Equiv.subLeft c1) _ _ (fun x => by simp)).symm]
  rw [← sum_range_zmodN, SX, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n hn
  rw [Finset.mem_range] at hn
  have hu : IsUnit (c1 - (n : ZMod (p ^ K))) ↔ ((n : ℕ) : ZMod p) ≠
      ZMod.castHom (dvd_pow_self p (by omega : K ≠ 0)) (ZMod p) c1 := by
    rw [isUnit_iff_cast hK, map_sub, map_natCast, ne_eq, ne_eq, sub_eq_zero, eq_comm]
  by_cases h : IsUnit (c1 - (n : ZMod (p ^ K)))
  · rw [if_pos h, if_pos (hu.mp h), sub_sub_cancel,
      show c2 - (c1 - (n : ZMod (p ^ K))) = (n : ZMod (p ^ K)) - (c1 - c2) by ring,
      G K hK, G K hK, ZMod.val_cast_of_lt hn, val_sub_nat hn]
    ring
  · rw [if_neg h, if_neg (fun e => h (hu.mpr e)), mul_zero]

end LT
