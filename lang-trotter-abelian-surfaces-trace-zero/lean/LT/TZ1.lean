import LT.Gek7
import LT.Val

/-!
# Trace-zero local factors for GSp₄: the rank-6 quadric count

For odd `p`, the number of pairs `(Y₁, Y₂)` of traceless 2×2 matrices over `ℤ/p^K`
(written as `(a,b,c)` with `Y² = (a²+bc)·I`) with `q(Y₁) = q(Y₂)` is
`∑_d Q(d)²`, and `p^K · ∑_d Q(d)² / p^{6K} = E(K)` with the recursion of the write-up.
-/

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

/-- `E(m) = ℓ^m · P(Q(u) ≡ 0 mod ℓ^m)` for the split rank-6 form. -/
noncomputable def Etz (p : ℕ) : ℕ → ℚ
  | 0 => 1
  | 1 => 1 + 1 / (p : ℚ) ^ 2 - 1 / (p : ℚ) ^ 3
  | (k + 2) => 1 + 1 / (p : ℚ) ^ 2 - 1 / (p : ℚ) ^ 3 - 1 / (p : ℚ) ^ 5 + Etz p k / (p : ℚ) ^ 4

lemma sb_zero {N n : ℕ} (hn : n < N) : sb N n 0 = n := by
  unfold sb; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hn]

lemma Csum_zero_eq (K : ℕ) : Csum p K 0 = ∑ n ∈ range (p ^ K), eps p K n ^ 2 := by
  unfold Csum
  apply Finset.sum_congr rfl; intro n hn
  rw [sb_zero (Finset.mem_range.mp hn)]; ring

lemma sum_zmod_val (N : ℕ) [NeZero N] (f : ℕ → ℚ) :
    ∑ d : ZMod N, f d.val = ∑ n ∈ range N, f n := by
  rw [← Fin.sum_univ_eq_sum_range]
  rcases N with _ | N
  · exact absurd rfl (NeZero.ne 0)
  · rfl

variable (hp2 : p ≠ 2)
include hp2

omit hp2 in
lemma C00 : Csum p 0 0 = 1 / (p : ℚ) ^ 2 := by
  rw [Csum_zero_eq]; simp [eps]

lemma C10 : Csum p 1 0 = 2 * (p - 1) / (p : ℚ) ^ 2 + 1 / (p : ℚ) ^ 2 := by
  unfold Csum
  rw [show (1 : ℕ) = 0 + 1 from rfl, split' 0, Cunits hp2 0 (δ := 0) (by simp) (by simp)]
  simp [sb, eps]
  ring

lemma C_rec0 (k : ℕ) :
    Csum p (k + 1 + 1) 0 = p ^ (k + 1) * (2 * (p - 1) / p ^ 2) +
      p ^ k * ((p - 1) * (lam p / p * (lam p / p))) + Csum p k 0 / p ^ 2 := by
  have := C_rec2 hp2 k 0 (Nat.zero_le _)
  simpa using this

/-- normalised: `E(K) = λ² − 2λ/p + C_K / p^K` -/
lemma Etz_eq_C (K : ℕ) :
    Etz p K = lam p ^ 2 - 2 * lam p / p + Csum p K 0 / (p : ℚ) ^ K := by
  have h0 : (p : ℚ) ≠ 0 := pQ
  induction K using Nat.strong_induction_on with
  | _ K ih =>
  rcases K with _ | _ | k
  · rw [C00]; simp [Etz, lam]; field_simp; ring
  · rw [C10 hp2]; simp [Etz, lam]; field_simp; ring
  · rw [C_rec0 hp2 k]
    have hk := ih k (by omega)
    have : Csum p k 0 = (Etz p k - lam p ^ 2 + 2 * lam p / p) * (p : ℚ) ^ k := by
      rw [hk]; field_simp; ring
    rw [this]; simp only [Etz, lam]; field_simp; ring

/-- **Quadric count.** `p^K · ∑_d Q(d;p^K)² / p^{6K} = E(K)`. -/
theorem quadric_count (K : ℕ) :
    (p : ℚ) ^ K * (∑ d : ZMod (p ^ K), ((Qcnt (p ^ K) d : ℕ) : ℚ) ^ 2) / (p : ℚ) ^ (6 * K)
      = Etz p K := by
  have h0 : (p : ℚ) ≠ 0 := pQ
  have hQ : ∀ d : ZMod (p ^ K), ((Qcnt (p ^ K) d : ℕ) : ℚ) ^ 2 =
      (p : ℚ) ^ (4 * K) * (lam p - eps p K d.val) ^ 2 := by
    intro d; rw [gekeler_all hp2 K d]; unfold rho; ring
  simp_rw [hQ]
  rw [← Finset.mul_sum, sum_zmod_val (N := p ^ K) (fun n => (lam p - eps p K n) ^ 2)]
  have hE := Esum_val hp2 K
  have hs : ∑ n ∈ range (p ^ K), (lam p - eps p K n) ^ 2 =
      (p : ℚ) ^ K * lam p ^ 2 - 2 * lam p * Esum p K + Csum p K 0 := by
    rw [Csum_zero_eq, Esum]
    have : ∀ n, (lam p - eps p K n) ^ 2 = lam p ^ 2 - 2 * lam p * eps p K n + eps p K n ^ 2 := by
      intro n; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  rw [hs, hE, Etz_eq_C hp2 K]
  push_cast
  field_simp
  ring

omit hp hp2 in
lemma ite_and_sum (N : ℕ) [NeZero N] (a b : ZMod N) :
    ∑ d : ZMod N, (if a = d ∧ b = d then (1 : ℚ) else 0) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h; simp
  · have : ∀ d, ¬ (a = d ∧ b = d) := fun d hd => h (hd.1.trans hd.2.symm)
    simp [this, h]

omit hp hp2 in
/-- the same count as a count of pairs of traceless matrices with equal `q` -/
lemma pairs_eq (N : ℕ) [NeZero N] :
    ((Finset.univ.filter (fun w : (ZMod N × ZMod N × ZMod N) × (ZMod N × ZMod N × ZMod N) =>
      w.1.1 ^ 2 + w.1.2.1 * w.1.2.2 = w.2.1 ^ 2 + w.2.2.1 * w.2.2.2)).card : ℚ) =
      ∑ d : ZMod N, ((Qcnt N d : ℕ) : ℚ) ^ 2 := by
  unfold Qcnt
  have : ∀ d : ZMod N, ((Finset.univ.filter (fun v : ZMod N × ZMod N × ZMod N =>
      v.1 ^ 2 + v.2.1 * v.2.2 = d)).card : ℚ) ^ 2 =
      ∑ v : ZMod N × ZMod N × ZMod N, ∑ w : ZMod N × ZMod N × ZMod N,
        (if v.1 ^ 2 + v.2.1 * v.2.2 = d ∧ w.1 ^ 2 + w.2.1 * w.2.2 = d then (1 : ℚ) else 0) := by
    intro d
    rw [sq, Finset.card_filter]; push_cast
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _
    split_ifs <;> simp_all
  simp_rw [this]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod N))), ite_and_sum]
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  push_cast
  rfl

end LT
