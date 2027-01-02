import LT.Gek3

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

/-- nonunits are p·y, each hit p times -/
lemma NU (k : ℕ) (f : ZMod (p ^ (k + 1)) → ℚ) :
    ∑ y : ZMod (p ^ (k + 1)), f ((p : ZMod (p ^ (k + 1))) * y) =
      p * ∑ x : ZMod (p ^ (k + 1)), (if pi k x = 0 then f x else 0) := by
  rw [← sum_range_zmodN, ← sum_range_zmodN]
  have h1 : ∑ n ∈ range (p ^ (k + 1)), (if pi k (n : ZMod (p ^ (k + 1))) = 0 then
      f (n : ZMod (p ^ (k + 1))) else 0) = ∑ y ∈ range (p ^ k), f ((p * y : ℕ) : ZMod (p ^ (k + 1))) := by
    rw [← nonunits k (fun n => f (n : ZMod (p ^ (k + 1))))]
    apply Finset.sum_congr rfl; intro n _; rw [map_natCast]
  rw [h1]
  rw [show range (p ^ (k + 1)) = range (p ^ k * p) by rw [pow_succ], sum_range_mul]
  have : ∀ q, ∑ r ∈ range (p ^ k), f ((p : ZMod (p ^ (k + 1))) * ((r + p ^ k * q : ℕ) : ZMod (p ^ (k + 1)))) =
      ∑ y ∈ range (p ^ k), f ((p * y : ℕ) : ZMod (p ^ (k + 1))) := by
    intro q; apply Finset.sum_congr rfl; intro r _
    congr 1; push_cast
    have : ((p : ZMod (p ^ (k + 1)))) * (p ^ k * q) = ((p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 1))) * q := by
      push_cast; ring
    rw [mul_add, this, ZMod.natCast_self, zero_mul, add_zero]
  simp_rw [this]; simp

lemma val_p2 (k : ℕ) (X : ZMod (p ^ (k + 1 + 1))) :
    ((p : ZMod (p ^ (k + 1 + 1))) ^ 2 * X).val = p ^ 2 * (X.val % p ^ k) := by
  have : (p : ZMod (p ^ (k + 1 + 1))) ^ 2 * X = ((p ^ 2 * X.val : ℕ) : ZMod (p ^ (k + 1 + 1))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  have hpk : p ^ 2 * p ^ k = p ^ (k + 1 + 1) := by rw [← pow_add, add_comm]
  have e := Nat.mul_mod_mul_left (p ^ 2) X.val (p ^ k)
  rw [hpk] at e
  rw [this, ZMod.val_natCast, e]

lemma CD (k : ℕ) (X d : ZMod (p ^ (k + 1 + 1))) :
    (p : ZMod (p ^ (k + 1 + 1))) ^ 2 * X = d ↔
      (p ^ 2 ∣ d.val ∧ pi2 k X = ((d.val / p ^ 2 : ℕ) : ZMod (p ^ k))) := by
  have hdlt : d.val / p ^ 2 < p ^ k := by
    have := ZMod.val_lt d
    rw [Nat.div_lt_iff_lt_mul (by have := hp.out.pos; positivity)]
    calc d.val < p ^ (k + 1 + 1) := this
      _ = p ^ k * p ^ 2 := pow_add p k 2
  have hpi2 : (pi2 k X).val = X.val % p ^ k := by
    rw [pi2, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [val_p2] at hv
    refine ⟨⟨_, hv.symm⟩, ?_⟩
    apply ZMod.val_injective
    rw [hpi2, ZMod.val_natCast, ← hv, Nat.mul_div_cancel_left _ (by have := hp.out.pos; positivity),
      Nat.mod_mod]
  · rintro ⟨⟨m, hm⟩, h2⟩
    apply ZMod.val_injective
    rw [val_p2]
    have := congrArg ZMod.val h2
    rw [hpi2, ZMod.val_natCast, Nat.mod_eq_of_lt hdlt, hm,
      Nat.mul_div_cancel_left _ (by have := hp.out.pos; positivity)] at this
    rw [this, hm]

lemma pi_zero_one (x : ZMod (p ^ (0 + 1))) (h : pi 0 x = 0) : x = 0 := by
  rw [pi_eq_val, ZMod.natCast_eq_zero_iff] at h
  have hlt : x.val < p := by have := ZMod.val_lt x; simpa using this
  have : x.val = 0 := by
    rcases h with ⟨c, hc⟩
    rcases c with _ | c
    · simpa using hc
    · have : p ≤ x.val := by rw [hc]; exact Nat.le_mul_of_pos_right p (by omega)
      omega
  exact (ZMod.val_eq_zero x).mp this

lemma Qcnt_zero (d : ZMod (p ^ 0)) : (Qcnt (p ^ 0) d : ℚ) = 1 := by
  unfold Qcnt
  have : (Finset.univ.filter (fun v : ZMod (p ^ 0) × ZMod (p ^ 0) × ZMod (p ^ 0) =>
      v.1 ^ 2 + v.2.1 * v.2.2 = d)) = Finset.univ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  rw [this, Finset.card_univ]
  simp [Fintype.card_prod, ZMod.card]

end LT
