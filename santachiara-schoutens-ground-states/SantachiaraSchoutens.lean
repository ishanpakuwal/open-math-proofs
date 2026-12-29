import Mathlib

/-!
# Santachiara–Schoutens N = 4 supersymmetric chain: definitions

A basis state of the periodic chain with `L` sites is recorded by its holes (empty sites)
in increasing order, each with the charge `q = N↑ - N↓ ∈ {-1,0,1}` of the cluster of
fermions that follows it (cyclically, up to the next hole).  A cluster of even size is a
singlet (`q = 0`), a cluster of odd size is a doublet (`q = ±1`).

`Q` (the paper's `Q̄↑`) adds an up fermion at a hole, merging the cluster before the hole
with the cluster after it.  The Jordan–Wigner sign is `(-1)^(number of fermions before the
hole) = (-1)^(position + index)`.  The amplitude is a function `amp` of the two merged
clusters (sizes and charges).
-/

namespace SS

abbrev St := List (ℕ × ℤ)

/-- position of hole number `r` -/
def pos (s : St) (r : ℕ) : ℕ := (s.getD r (0, 0)).1
/-- charge of the cluster after hole number `r` -/
def chg (s : St) (r : ℕ) : ℤ := (s.getD r (0, 0)).2

/-- size of the cluster after hole number `r` (cyclically) -/
def csize (L : ℕ) (s : St) (r : ℕ) : ℕ :=
  (s.getD (r + 1) (pos s 0 + L, 0)).1 - pos s r - 1

/-- index of the hole before hole `r` (cyclically) -/
def prev (s : St) (r : ℕ) : ℕ := if r = 0 then s.length - 1 else r - 1

/-- the state after filling hole `r` -/
def merged (s : St) (r : ℕ) : St :=
  (s.set (prev s r) (pos s (prev s r), chg s (prev s r) + chg s r + 1)).eraseIdx r

/-- coefficient of filling hole `r` -/
def coef (L : ℕ) (amp : ℕ → ℤ → ℕ → ℤ → ℚ) (s : St) (r : ℕ) : ℚ :=
  (-1 : ℚ) ^ (pos s r + r) *
    amp (csize L s (prev s r)) (chg s (prev s r)) (csize L s r) (chg s r)

/-- image of one basis state -/
noncomputable def qvec (L : ℕ) (amp : ℕ → ℤ → ℕ → ℤ → ℚ) (s : St) : St →₀ ℚ :=
  if s.length < 2 then 0
  else ∑ r ∈ Finset.range s.length, coef L amp s r • Finsupp.single (merged s r) 1

/-- the supercharge -/
noncomputable def Q (L : ℕ) (amp : ℕ → ℤ → ℕ → ℤ → ℚ) : (St →₀ ℚ) →ₗ[ℚ] (St →₀ ℚ) :=
  Finsupp.linearCombination ℚ (qvec L amp)

/-- valid basis states -/
def valid (L : ℕ) (s : St) : Prop :=
  s ≠ [] ∧ List.IsChain (fun a b => a.1 < b.1) s ∧ (∀ x ∈ s, x.1 < L ∧ -1 ≤ x.2 ∧ x.2 ≤ 1) ∧
    ∀ r < s.length, Even ((csize L s r : ℤ) - chg s r)

/-- the plain merge operator: amplitude 1 when the merged charge stays in `{-1,0,1}` -/
def amp1 (_s1 : ℕ) (q1 : ℤ) (_s2 : ℕ) (q2 : ℤ) : ℚ :=
  if -1 ≤ q1 + q2 + 1 ∧ q1 + q2 + 1 ≤ 1 then 1 else 0

/-- The paper's amplitudes (Santachiara–Schoutens, cond-mat/0503354, unnormalised
amplitudes of `Q̄↑` listed before Eq. (12)), with the sign repairs that make the operator
nilpotent: `t, z, z'` carry an extra `-1`, and `y, x(2n,2m+1)` an extra `(-1)^n`.
Cases by the parities of the two merged clusters, as in the paper's Eq. (8). -/
def paperAmp (s1 : ℕ) (q1 : ℤ) (s2 : ℕ) (q2 : ℤ) : ℚ :=
  if s1 % 2 = 1 ∧ s2 % 2 = 1 then
    (let n := (s1 + s2 + 1) / 2; let m := (s1 + 1) / 2
     if q1 = 1 ∧ q2 = -1 then (-1) ^ ((m - 1) * (n - 1)) * (n.choose (m - 1))      -- z
     else if q1 = -1 ∧ q2 = 1 then (-1) ^ (m * (n - 1)) * (n.choose m)             -- z'
     else if q1 = -1 ∧ q2 = -1 then (-1) ^ (m * n) * ((n + 1).choose m)             -- t
     else 0)
  else if s1 % 2 = 0 ∧ s2 % 2 = 0 then
    (let n := (s1 + s2) / 2; let m := s1 / 2
     (-1) ^ (n * (m + 1)) * (n.choose m))                                          -- y
  else if s1 % 2 = 0 then
    (let n := (s1 + s2 + 1) / 2; let m := s1 / 2
     if q2 = -1 then (-1) ^ (n * (m + 1)) * (n.choose m) else 0)                   -- x(2n,2m+1)
  else
    (let n := (s1 + s2 + 1) / 2; let m := (s1 + 1) / 2
     if q1 = -1 then (-1) ^ (m * (n - 1)) * (n.choose m) else 0)                   -- x(2n,2m)

/-- the cocycle: minus the sum of the single-cluster states with adjacent holes -/
noncomputable def psi (L : ℕ) : St →₀ ℚ :=
  (∑ i ∈ Finset.range (L - 1), (-1 : ℚ) • Finsupp.single [(i, (0 : ℤ)), (i + 1, 0)] 1) +
    Finsupp.single [(0, (0 : ℤ)), (L - 1, 0)] 1

/-- the dual functional on two-hole states of total charge zero -/
def phi (L : ℕ) : St → ℚ
  | [(i, qi), (j, qj)] =>
      if qi + qj = 0 then
        (if qi = 0 then (L : ℚ) - 2 * ((j : ℚ) - i)
         else if qi = -1 then 2 * ((j : ℚ) - i) else -2 * ((L : ℚ) - ((j : ℚ) - i)))
      else 0
  | _ => 0

noncomputable def Phi (L : ℕ) : (St →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (phi L)

end SS
namespace SS
open Finset

lemma qvec_two (L : ℕ) (amp : ℕ → ℤ → ℕ → ℤ → ℚ) (i j : ℕ) (a b : ℤ) :
    qvec L amp [(i, a), (j, b)] =
      ((-1 : ℚ) ^ i * amp (i + L - j - 1) b (j - i - 1) a) • Finsupp.single [(j, b + a + 1)] 1 +
      ((-1 : ℚ) ^ (j + 1) * amp (j - i - 1) a (i + L - j - 1) b) • Finsupp.single [(i, a + b + 1)] 1 := by
  simp [qvec, sum_range_succ, coef, merged, prev, pos, chg, csize]

end SS
namespace SS
open Finset

lemma telescope {M : Type*} [AddCommGroup M] [Module ℚ M] (e : ℕ → M) (n : ℕ) :
    ∑ i ∈ range n, (-1 : ℚ) ^ i • (e (i + 1) + e i) = e 0 - (-1 : ℚ) ^ n • e n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    simp only [smul_add, neg_smul, one_smul, mul_neg, mul_one]
    abel

theorem Q_psi (L : ℕ) (hL : Even L) (h4 : 4 ≤ L) : Q L amp1 (psi L) = 0 := by
  simp only [psi, map_add, map_sum, map_smul, Q, Finsupp.linearCombination_single, one_smul]
  have hS : ∀ i, qvec L amp1 [(i, (0:ℤ)), (i + 1, 0)] =
      (-1 : ℚ) ^ i • (Finsupp.single [(i + 1, (1:ℤ))] 1 + Finsupp.single [(i, (1:ℤ))] 1) := by
    intro i
    rw [qvec_two]; simp [amp1, pow_succ, smul_add]
  have hE : qvec L amp1 [(0, (0:ℤ)), (L - 1, 0)] =
      Finsupp.single [(L - 1, (1:ℤ))] 1 + Finsupp.single [(0, (1:ℤ))] 1 := by
    rw [qvec_two]
    obtain ⟨k, hk⟩ := hL
    have : L - 1 + 1 = 2 * k := by omega
    simp [amp1, this, pow_mul]
  simp only [hS, hE, smul_smul]
  have ht := telescope (fun k => (Finsupp.single [(k, (1:ℤ))] (1:ℚ) : St →₀ ℚ)) (L - 1)
  have hodd : (-1 : ℚ) ^ (L - 1) = -1 := by
    obtain ⟨k, hk⟩ := hL
    have : L - 1 = 2 * (k - 1) + 1 := by omega
    rw [this, pow_succ, pow_mul]; norm_num
  rw [hodd] at ht
  simp only [neg_mul, one_mul, neg_smul, Finset.sum_neg_distrib, ht]
  simp
  abel

theorem Phi_psi (L : ℕ) (hL : Even L) (h4 : 4 ≤ L) :
    Phi L (psi L) = -((L : ℚ) * ((L : ℚ) - 2)) := by
  simp only [psi, map_add, map_sum, map_smul, Phi, Finsupp.linearCombination_single, one_smul,
    smul_eq_mul]
  simp [phi]
  have : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [this]; ring

end SS
namespace SS
open Finset

lemma neg1pow_even {n : ℕ} (h : Even n) : (-1 : ℚ) ^ n = 1 := h.neg_one_pow
lemma neg1pow_odd {n : ℕ} (h : Odd n) : (-1 : ℚ) ^ n = -1 := h.neg_one_pow

lemma par_of (a : ℕ) (q : ℤ) (h : Even ((a : ℤ) - q)) (hq : q = 0 ∨ q = 1 ∨ q = -1) :
    (q = 0 ∧ Even a) ∨ (q ≠ 0 ∧ Odd a) := by
  rcases hq with rfl | rfl | rfl
  · left; refine ⟨rfl, ?_⟩; simpa using (Int.even_coe_nat a).mp (by simpa using h)
  · right; refine ⟨by norm_num, ?_⟩
    have : Odd (a : ℤ) := by
      have := h.add_one; simpa using this
    exact (Int.odd_coe_nat a).mp this
  · right; refine ⟨by norm_num, ?_⟩
    have : Odd (a : ℤ) := by
      have := h.sub_odd odd_one; simpa using this
    exact (Int.odd_coe_nat a).mp this

/-- the six-case identity -/
lemma core (h1 a b c : ℕ) (q1 q2 q3 : ℤ)
    (h1q : q1 = 0 ∨ q1 = 1 ∨ q1 = -1) (h2q : q2 = 0 ∨ q2 = 1 ∨ q2 = -1)
    (h3q : q3 = 0 ∨ q3 = 1 ∨ q3 = -1)
    (pa : Even ((a : ℤ) - q1)) (pb : Even ((b : ℤ) - q2)) (pc : Even ((c : ℤ) - q3)) :
    (-1 : ℚ) ^ h1 * amp1 c q3 a q1 * phi (a + b + c + 3) [(h1 + a + 1, q2), (h1 + a + b + 2, q3 + q1 + 1)]
    + (-1 : ℚ) ^ (h1 + a + 1 + 1) * amp1 a q1 b q2 * phi (a + b + c + 3) [(h1, q1 + q2 + 1), (h1 + a + b + 2, q3)]
    + (-1 : ℚ) ^ (h1 + a + b + 2 + 2) * amp1 b q2 c q3 * phi (a + b + c + 3) [(h1, q1), (h1 + a + 1, q2 + q3 + 1)]
    = 0 := by
  have ea := par_of a q1 pa h1q
  have eb := par_of b q2 pb h2q
  have ec := par_of c q3 pc h3q
  rcases h1q with rfl | rfl | rfl <;> rcases h2q with rfl | rfl | rfl <;>
    rcases h3q with rfl | rfl | rfl <;>
    simp only [ne_eq, not_true_eq_false, false_and, true_and, false_or, or_false,
      one_ne_zero, neg_eq_zero, not_false_eq_true] at ea eb ec <;>
    simp only [amp1, phi, pow_add] <;> norm_num <;>
    (try rw [neg1pow_even ea]) <;> (try rw [neg1pow_odd ea]) <;>
    (try rw [neg1pow_even eb]) <;> (try rw [neg1pow_odd eb]) <;>
    (try rw [neg1pow_even ec]) <;> (try rw [neg1pow_odd ec]) <;>
    push_cast <;> ring

end SS
namespace SS
open Finset

lemma phi_eq_zero_of_len (L : ℕ) (t : St) (h : t.length ≠ 2) : phi L t = 0 := by
  match t, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [(i, qi), (j, qj)], h => simp at h
  | _ :: _ :: _ :: _, _ => rfl

lemma merged_length (s : St) (r : ℕ) (hr : r < s.length) :
    (merged s r).length = s.length - 1 := by
  simp [merged, List.length_eraseIdx, hr]

lemma Phi_qvec_eq (L : ℕ) (amp : ℕ → ℤ → ℕ → ℤ → ℚ) (s : St) (h2 : 2 ≤ s.length) :
    Phi L (qvec L amp s) = ∑ r ∈ range s.length, coef L amp s r * phi L (merged s r) := by
  simp [qvec, show ¬ s.length < 2 by omega, Phi, map_sum, Finsupp.linearCombination_single]

lemma Phi_qvec_three (L : ℕ) (amp : ℕ → ℤ → ℕ → ℤ → ℚ) (h1 h2 h3 : ℕ) (q1 q2 q3 : ℤ) :
    Phi L (qvec L amp [(h1, q1), (h2, q2), (h3, q3)]) =
      (-1 : ℚ) ^ h1 * amp (h1 + L - h3 - 1) q3 (h2 - h1 - 1) q1 * phi L [(h2, q2), (h3, q3 + q1 + 1)]
      + (-1 : ℚ) ^ (h2 + 1) * amp (h2 - h1 - 1) q1 (h3 - h2 - 1) q2 * phi L [(h1, q1 + q2 + 1), (h3, q3)]
      + (-1 : ℚ) ^ (h3 + 2) * amp (h3 - h2 - 1) q2 (h1 + L - h3 - 1) q3 * phi L [(h1, q1), (h2, q2 + q3 + 1)] := by
  rw [Phi_qvec_eq _ _ _ (by simp)]
  simp [sum_range_succ, coef, merged, prev, pos, chg, csize]

theorem Phi_Q_single (L : ℕ) (s : St) (hs : valid L s) : Phi L (qvec L amp1 s) = 0 := by
  obtain ⟨hne, hch, hb, hpar⟩ := hs
  by_cases h2 : s.length < 2
  · simp [qvec, h2]
  push_neg at h2
  by_cases h3 : s.length = 3
  · match s, h3, hch, hb, hpar with
    | [(h1, q1), (h2, q2), (h3, q3)], _, hch, hb, hpar =>
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
      obtain ⟨l12, l23⟩ := hch
      have b3 := hb (h3, q3) (by simp)
      have bq1 := hb (h1, q1) (by simp)
      have bq2 := hb (h2, q2) (by simp)
      rw [Phi_qvec_three]
      obtain ⟨a, rfl⟩ : ∃ a, h2 = h1 + a + 1 := ⟨h2 - h1 - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, h3 = h1 + a + b + 2 := ⟨h3 - h1 - a - 2, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c, L = a + b + c + 3 := ⟨L - a - b - 3, by simp at b3; omega⟩
      have p0 := hpar 0 (by simp)
      have p1 := hpar 1 (by simp)
      have p2 := hpar 2 (by simp)
      simp only [csize, pos, chg, List.getD_cons_zero, List.getD_cons_succ] at p0 p1 p2
      have e1 : h1 + (a + b + c + 3) - (h1 + a + b + 2) - 1 = c := by omega
      have e2 : h1 + a + 1 - h1 - 1 = a := by omega
      have e3 : h1 + a + b + 2 - (h1 + a + 1) - 1 = b := by omega
      have e4 : h1 + a + b + 2 + 1 - 1 = h1 + a + b + 2 := by omega
      simp only [List.getD_eq_getElem?_getD, List.length_cons, List.length_nil] at p0 p1 p2
      norm_num [e1, e2, e3] at p0 p1 p2
      have e5 : h1 + a + b + 1 - (h1 + a) = b + 1 := by omega
      rw [e5] at p1
      push_cast at p1
      rw [e1, e2, e3]
      have hq : ∀ q : ℤ, -1 ≤ q → q ≤ 1 → q = 0 ∨ q = 1 ∨ q = -1 := by intro q h h'; omega
      have := core h1 a b c q1 q2 q3 (hq _ bq1.2.1 bq1.2.2) (hq _ bq2.2.1 bq2.2.2) (hq _ b3.2.1 b3.2.2)
        (by simpa using p0) (by simpa using p1) (by simpa using p2)
      simpa [add_assoc] using this
  · rw [Phi_qvec_eq _ _ _ h2]
    apply sum_eq_zero
    intro r hr
    rw [phi_eq_zero_of_len, mul_zero]
    rw [merged_length _ _ (mem_range.mp hr)]
    omega

end SS
namespace SS
open Finset

/-- number of down spins in a cluster of size `s` and charge `q` -/
def dn (s : ℕ) (q : ℤ) : ℕ := ((s : ℤ) - q).toNat / 2

/-- weight of a cluster starting at site `st` -/
def w (s : ℕ) (q : ℤ) (st : ℕ) : ℚ :=
  ((dn s q).factorial : ℚ) * (-1) ^ ((dn s q).choose 2 + st * dn s q)

lemma choose_two_add (x y : ℕ) : (x + y).choose 2 = x.choose 2 + y.choose 2 + x * y := by
  apply Nat.cast_injective (R := ℚ)
  push_cast [Nat.cast_choose_two]
  ring

lemma neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) : (-1 : ℚ) ^ a = (-1) ^ b := by
  have h1 : (-1 : ℚ) ^ a * (-1) ^ b = 1 := by rw [← pow_add, h.neg_one_pow]
  have h2 : (-1 : ℚ) ^ b * (-1) ^ b = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℚ) ^ a = (-1) ^ a * ((-1) ^ b * (-1) ^ b) := by rw [h2, mul_one]
    _ = ((-1) ^ a * (-1) ^ b) * (-1) ^ b := by ring
    _ = (-1) ^ b := by rw [h1, one_mul]

/-- sign identity used by the change of basis -/
lemma sgn_merge (d1 d2 σ τ s1 : ℕ) (hτ : Even (τ + σ + s1 + 1)) :
    (-1 : ℚ) ^ (d1.choose 2 + σ * d1) * (-1) ^ (d2.choose 2 + τ * d2) =
      (-1) ^ ((d1 + d2).choose 2 + σ * (d1 + d2)) * (-1) ^ (d2 * (d1 + s1 + 1)) := by
  rw [← pow_add, ← pow_add]
  apply neg_one_pow_eq_of_even_add
  rw [choose_two_add]
  have : d1.choose 2 + σ * d1 + (d2.choose 2 + τ * d2) +
      (d1.choose 2 + d2.choose 2 + d1 * d2 + σ * (d1 + d2) + d2 * (d1 + s1 + 1)) =
      2 * (d1.choose 2 + d2.choose 2 + σ * d1 + d1 * d2) + d2 * (τ + σ + s1 + 1) := by ring
  rw [this]
  exact (even_two_mul _).add (hτ.mul_left _)

lemma dn_odd_up (k : ℕ) : dn (2 * k + 1) 1 = k := by
  unfold dn; have : ((2 * k + 1 : ℕ) : ℤ) - 1 = ((2 * k : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]; omega
lemma dn_odd_dn (k : ℕ) : dn (2 * k + 1) (-1) = k + 1 := by
  unfold dn; have : ((2 * k + 1 : ℕ) : ℤ) - -1 = ((2 * k + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]; omega
lemma dn_even (k : ℕ) : dn (2 * k) 0 = k := by
  unfold dn; simp only [sub_zero, Int.toNat_natCast]; omega

/-- the paper's amplitude in closed form -/
lemma paperAmp_eq (s1 s2 : ℕ) (q1 q2 : ℤ) (h1 : -1 ≤ q1 ∧ q1 ≤ 1) (h2 : -1 ≤ q2 ∧ q2 ≤ 1)
    (p1 : Even ((s1 : ℤ) - q1)) (p2 : Even ((s2 : ℤ) - q2)) :
    paperAmp s1 q1 s2 q2 = amp1 s1 q1 s2 q2 *
      ((-1) ^ (dn s2 q2 * (dn s1 q1 + s1 + 1)) * ((dn s1 q1 + dn s2 q2).choose (dn s1 q1))) := by
  have e1 := par_of s1 q1 p1 (by omega)
  have e2 := par_of s2 q2 p2 (by omega)
  rcases e1 with ⟨rfl, ⟨k, hk⟩⟩ | ⟨hq1, ⟨k, hk⟩⟩ <;> rcases e2 with ⟨rfl, ⟨l, hl⟩⟩ | ⟨hq2, ⟨l, hl⟩⟩
  · -- even, even : y
    have hk' : s1 = 2 * k := by omega
    have hl' : s2 = 2 * l := by omega
    subst hk' hl'
    rw [dn_even, dn_even]
    have hn : (2 * k + 2 * l) / 2 = k + l := by omega
    have hm : 2 * k / 2 = k := by omega
    simp only [paperAmp, amp1, hn, hm, show (2 * k) % 2 = 0 by omega, show (2 * l) % 2 = 0 by omega]
    norm_num
    first | (left; apply neg_one_pow_eq_of_even_add) | (congr 1; apply neg_one_pow_eq_of_even_add)
    have : (k + l) * (k + 1) + l * (k + 2 * k + 1) = 2 * (k * l + l * k + l + (k * (k+1)) / 2) + 0 := by
      have := Nat.even_mul_succ_self k
      obtain ⟨t, ht⟩ := this
      rw [show (k * (k + 1)) / 2 = t by omega]; nlinarith [ht]
    rw [this]; exact (even_two_mul _).add ⟨0, rfl⟩
  · -- even, odd
    have hk' : s1 = 2 * k := by omega
    subst hk' hl
    rcases (show q2 = 1 ∨ q2 = -1 by omega) with rfl | rfl
    · simp [paperAmp, amp1, show (2 * k) % 2 = 0 by omega, show (2 * l + 1) % 2 = 1 by omega]
    · rw [dn_even, dn_odd_dn]
      have hn : (2 * k + (2 * l + 1) + 1) / 2 = k + l + 1 := by omega
      have hm : 2 * k / 2 = k := by omega
      simp only [paperAmp, amp1, hn, hm, show (2 * k) % 2 = 0 by omega,
        show (2 * l + 1) % 2 = 1 by omega]
      norm_num
      try simp only [show k + 1 + l = k + l + 1 by ring, show k + (l + 1) = k + l + 1 by ring, show k + 1 + (l + 1) = k + l + 1 + 1 by ring, show k + 1 - 1 = k by omega, show k + l + 1 - 1 = k + l by omega]
      first | (left; apply neg_one_pow_eq_of_even_add) | (congr 1; apply neg_one_pow_eq_of_even_add)
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
      have : (k + l + 1) * (k + 1) + (l + 1) * (k + 2 * k + 1) = 2 * (t + (l+1) * (k+1) + (l+1) * k) := by
        nlinarith [ht]
      rw [this]; exact even_two_mul _
  · -- odd, even
    have hl' : s2 = 2 * l := by omega
    subst hk hl'
    rcases (show q1 = 1 ∨ q1 = -1 by omega) with rfl | rfl
    · simp [paperAmp, amp1, show (2 * l) % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega]
    · rw [dn_odd_dn, dn_even]
      have hn : (2 * k + 1 + 2 * l + 1) / 2 = k + l + 1 := by omega
      have hm : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      simp only [paperAmp, amp1, hn, hm, show (2 * l) % 2 = 0 by omega,
        show (2 * k + 1) % 2 = 1 by omega]
      norm_num
      try simp only [show k + 1 + l = k + l + 1 by ring, show k + (l + 1) = k + l + 1 by ring, show k + 1 + (l + 1) = k + l + 1 + 1 by ring, show k + 1 - 1 = k by omega, show k + l + 1 - 1 = k + l by omega]
      first | (left; apply neg_one_pow_eq_of_even_add) | (congr 1; apply neg_one_pow_eq_of_even_add)
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
      have : (k + 1) * (k + l) + l * (k + 1 + (2 * k + 1) + 1) = 2 * (t + l * (k+1) + l * (k + 1)) := by
        nlinarith [ht]
      rw [this]; exact even_two_mul _
  · -- odd, odd
    subst hk hl
    have hn : (2 * k + 1 + (2 * l + 1) + 1) / 2 = k + l + 1 := by omega
    have hm : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rcases (show q1 = 1 ∨ q1 = -1 by omega) with rfl | rfl <;>
      rcases (show q2 = 1 ∨ q2 = -1 by omega) with rfl | rfl
    · simp [paperAmp, amp1]
    · rw [dn_odd_up, dn_odd_dn]
      simp only [paperAmp, amp1, hn, hm, show (2 * k + 1) % 2 = 1 by omega,
        show (2 * l + 1) % 2 = 1 by omega]
      norm_num
      try simp only [show k + 1 + l = k + l + 1 by ring, show k + (l + 1) = k + l + 1 by ring, show k + 1 + (l + 1) = k + l + 1 + 1 by ring, show k + 1 - 1 = k by omega, show k + l + 1 - 1 = k + l by omega]
      first | (left; apply neg_one_pow_eq_of_even_add) | (congr 1; apply neg_one_pow_eq_of_even_add)
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
      have : k * (k + l) + (l + 1) * (k + (2 * k + 1) + 1) = 2 * (t + k * l + (l + 1) * (k + 1)) := by
        nlinarith [ht]
      rw [this]; exact even_two_mul _
    · rw [dn_odd_dn, dn_odd_up]
      simp only [paperAmp, amp1, hn, hm, show (2 * k + 1) % 2 = 1 by omega,
        show (2 * l + 1) % 2 = 1 by omega]
      norm_num
      try simp only [show k + 1 + l = k + l + 1 by ring, show k + (l + 1) = k + l + 1 by ring, show k + 1 + (l + 1) = k + l + 1 + 1 by ring, show k + 1 - 1 = k by omega, show k + l + 1 - 1 = k + l by omega]
      first | (left; apply neg_one_pow_eq_of_even_add) | (congr 1; apply neg_one_pow_eq_of_even_add)
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
      have : (k + 1) * (k + l) + l * (k + 1 + (2 * k + 1) + 1) = 2 * (t + l * (k + 1) + l * (k + 1)) := by
        nlinarith [ht]
      rw [this]; exact even_two_mul _
    · rw [dn_odd_dn, dn_odd_dn]
      simp only [paperAmp, amp1, hn, hm, show (2 * k + 1) % 2 = 1 by omega,
        show (2 * l + 1) % 2 = 1 by omega]
      norm_num
      try simp only [show k + 1 + l = k + l + 1 by ring, show k + (l + 1) = k + l + 1 by ring, show k + 1 + (l + 1) = k + l + 1 + 1 by ring, show k + 1 - 1 = k by omega, show k + l + 1 - 1 = k + l by omega]
      first | (left; apply neg_one_pow_eq_of_even_add) | (congr 1; apply neg_one_pow_eq_of_even_add)
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
      have : (k + 1) * (k + l + 1) + (l + 1) * (k + 1 + (2 * k + 1) + 1) =
          2 * (t + (l + 1) * (k + 1) + (l + 1) * (k + 1)) := by
        nlinarith [ht]
      rw [this]; exact even_two_mul _

end SS
namespace SS
open Finset

lemma nonneg_of (s : ℕ) (q : ℤ) (hq : -1 ≤ q ∧ q ≤ 1) (p : Even ((s : ℤ) - q)) : 0 ≤ (s : ℤ) - q := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : q = 0 := by
      rcases (show q = -1 ∨ q = 0 ∨ q = 1 by omega) with rfl | rfl | rfl
      · exact absurd p (by decide)
      · rfl
      · exact absurd p (by decide)
    simp [this]
  · omega

lemma dn_spec (s : ℕ) (q : ℤ) (hq : -1 ≤ q ∧ q ≤ 1) (p : Even ((s : ℤ) - q)) :
    ((dn s q : ℕ) : ℤ) * 2 = (s : ℤ) - q := by
  obtain ⟨t, ht⟩ := p
  have h0 := nonneg_of s q hq ⟨t, ht⟩
  unfold dn
  have : ((s : ℤ) - q).toNat = 2 * t.toNat := by omega
  rw [this]; push_cast; omega

lemma dn_merge (s1 s2 : ℕ) (q1 q2 : ℤ) (h1 : -1 ≤ q1 ∧ q1 ≤ 1) (h2 : -1 ≤ q2 ∧ q2 ≤ 1)
    (p1 : Even ((s1 : ℤ) - q1)) (p2 : Even ((s2 : ℤ) - q2)) (h3 : -1 ≤ q1 + q2 + 1 ∧ q1 + q2 + 1 ≤ 1) :
    dn (s1 + s2 + 1) (q1 + q2 + 1) = dn s1 q1 + dn s2 q2 := by
  have e1 := dn_spec s1 q1 h1 p1
  have e2 := dn_spec s2 q2 h2 p2
  have p3 : Even (((s1 + s2 + 1 : ℕ) : ℤ) - (q1 + q2 + 1)) := by
    have : ((s1 + s2 + 1 : ℕ) : ℤ) - (q1 + q2 + 1) = ((s1 : ℤ) - q1) + ((s2 : ℤ) - q2) := by
      push_cast; ring
    rw [this]; exact p1.add p2
  have e3 := dn_spec (s1 + s2 + 1) (q1 + q2 + 1) h3 p3
  have : ((dn (s1 + s2 + 1) (q1 + q2 + 1) : ℕ) : ℤ) = ((dn s1 q1 + dn s2 q2 : ℕ) : ℤ) := by
    push_cast at e1 e2 e3 ⊢; omega
  exact_mod_cast this

/-- the change of basis, one merge at a time -/
lemma gauge_merge (s1 s2 : ℕ) (q1 q2 : ℤ) (h1 : -1 ≤ q1 ∧ q1 ≤ 1) (h2 : -1 ≤ q2 ∧ q2 ≤ 1)
    (p1 : Even ((s1 : ℤ) - q1)) (p2 : Even ((s2 : ℤ) - q2)) (σ τ : ℕ) (hτ : Even (τ + σ + s1 + 1)) :
    paperAmp s1 q1 s2 q2 * (w s1 q1 σ * w s2 q2 τ) = amp1 s1 q1 s2 q2 * w (s1 + s2 + 1) (q1 + q2 + 1) σ := by
  rw [paperAmp_eq s1 s2 q1 q2 h1 h2 p1 p2]
  by_cases h3 : -1 ≤ q1 + q2 + 1 ∧ q1 + q2 + 1 ≤ 1
  · have ha : amp1 s1 q1 s2 q2 = 1 := by simp [amp1, h3]
    rw [ha]
    simp only [w, one_mul]
    rw [dn_merge s1 s2 q1 q2 h1 h2 p1 p2 h3]
    set d1 := dn s1 q1; set d2 := dn s2 q2
    have hf : ((d1 + d2).choose d1 : ℚ) * (d1.factorial * d2.factorial) = (d1 + d2).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show d1 ≤ d1 + d2 by omega)
      rw [show d1 + d2 - d1 = d2 by omega] at this
      exact_mod_cast (by rw [← this]; ring : ((d1 + d2).choose d1 * (d1.factorial * d2.factorial) : ℕ) = _)
    have hs := sgn_merge d1 d2 σ τ s1 hτ
    calc (-1 : ℚ) ^ (d2 * (d1 + s1 + 1)) * ((d1 + d2).choose d1 : ℚ) *
          (d1.factorial * (-1) ^ (d1.choose 2 + σ * d1) * (d2.factorial * (-1) ^ (d2.choose 2 + τ * d2)))
        = ((d1 + d2).choose d1 * (d1.factorial * d2.factorial)) * ((-1) ^ (d2 * (d1 + s1 + 1)) *
            ((-1) ^ (d1.choose 2 + σ * d1) * (-1) ^ (d2.choose 2 + τ * d2))) := by ring
      _ = (d1 + d2).factorial * ((-1) ^ (d2 * (d1 + s1 + 1)) *
            ((-1) ^ ((d1 + d2).choose 2 + σ * (d1 + d2)) * (-1) ^ (d2 * (d1 + s1 + 1)))) := by
            rw [hf, hs]
      _ = (d1 + d2).factorial * (-1) ^ ((d1 + d2).choose 2 + σ * (d1 + d2)) := by
            rw [show ((-1 : ℚ) ^ (d2 * (d1 + s1 + 1)) * ((-1) ^ ((d1 + d2).choose 2 + σ * (d1 + d2)) *
              (-1) ^ (d2 * (d1 + s1 + 1)))) = ((-1) ^ (d2 * (d1 + s1 + 1)) * (-1) ^ (d2 * (d1 + s1 + 1))) *
              (-1) ^ ((d1 + d2).choose 2 + σ * (d1 + d2)) by ring, ← pow_add, ← two_mul, pow_mul]
            norm_num
  · have ha : amp1 s1 q1 s2 q2 = 0 := by simp only [amp1, if_neg h3]
    simp [ha]

end SS
namespace SS
open Finset

/-- weight of a basis state: product of the cluster weights -/
def W (L : ℕ) (s : St) : ℚ := ∏ r ∈ range s.length, w (csize L s r) (chg s r) (pos s r + 1)

lemma w_ne_zero (s : ℕ) (q : ℤ) (st : ℕ) : w s q st ≠ 0 := by
  unfold w; apply mul_ne_zero
  · exact_mod_cast Nat.factorial_ne_zero _
  · exact pow_ne_zero _ (by norm_num)

lemma W_ne_zero (L : ℕ) (s : St) : W L s ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ => w_ne_zero _ _ _)

lemma coef_three (L : ℕ) (amp : ℕ → ℤ → ℕ → ℤ → ℚ) (h1 h2 h3 : ℕ) (q1 q2 q3 : ℤ) :
    coef L amp [(h1, q1), (h2, q2), (h3, q3)] 0 = (-1) ^ h1 * amp (h1 + L - h3 - 1) q3 (h2 - h1 - 1) q1 ∧
    coef L amp [(h1, q1), (h2, q2), (h3, q3)] 1 = (-1) ^ (h2 + 1) * amp (h2 - h1 - 1) q1 (h3 - h2 - 1) q2 ∧
    coef L amp [(h1, q1), (h2, q2), (h3, q3)] 2 = (-1) ^ (h3 + 2) * amp (h3 - h2 - 1) q2 (h1 + L - h3 - 1) q3 := by
  simp [coef, prev, pos, chg, csize]

lemma coef_two (L : ℕ) (amp : ℕ → ℤ → ℕ → ℤ → ℚ) (i j : ℕ) (q1 q2 : ℤ) :
    coef L amp [(i, q1), (j, q2)] 0 = (-1) ^ i * amp (i + L - j - 1) q2 (j - i - 1) q1 ∧
    coef L amp [(i, q1), (j, q2)] 1 = (-1) ^ (j + 1) * amp (j - i - 1) q1 (i + L - j - 1) q2 := by
  simp [coef, prev, pos, chg, csize]

lemma W_three (L h1 h2 h3 : ℕ) (q1 q2 q3 : ℤ) :
    W L [(h1, q1), (h2, q2), (h3, q3)] =
      w (h2 - h1 - 1) q1 (h1 + 1) * w (h3 - h2 - 1) q2 (h2 + 1) * w (h1 + L - h3 - 1) q3 (h3 + 1) := by
  simp [W, prod_range_succ, csize, pos, chg]

lemma W_two (L i j : ℕ) (q1 q2 : ℤ) :
    W L [(i, q1), (j, q2)] = w (j - i - 1) q1 (i + 1) * w (i + L - j - 1) q2 (j + 1) := by
  simp [W, prod_range_succ, csize, pos, chg]

lemma W_one (L i : ℕ) (q : ℤ) : W L [(i, q)] = w (i + L - i - 1) q (i + 1) := by
  simp [W, csize, pos, chg]

/-- change of basis on two-hole states -/
lemma coef_rel_two (L : ℕ) (hL : Even L) (s : St) (hs : valid L s) (h2 : s.length = 2)
    (r : ℕ) (hr : r < 2) :
    coef L paperAmp s r * W L s = coef L amp1 s r * W L (merged s r) := by
  obtain ⟨hne, hch, hb, hpar⟩ := hs
  match s, h2, hch, hb, hpar with
  | [(i, q1), (j, q2)], _, hch, hb, hpar =>
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have bi := hb (i, q1) (by simp)
    have bj := hb (j, q2) (by simp)
    have p0 := hpar 0 (by simp)
    have p1 := hpar 1 (by simp)
    simp only [csize, pos, chg, List.getD_eq_getElem?_getD] at p0 p1
    norm_num at p0 p1
    simp at bi bj hch
    obtain ⟨a, rfl⟩ : ∃ a, j = i + a + 1 := ⟨j - i - 1, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, i + L = i + a + 1 + c + 1 := ⟨L - a - 2, by omega⟩
    have e1 : i + L - (i + a + 1) - 1 = c := by omega
    have e2 : i + a + 1 - i - 1 = a := by omega
    have pa : Even ((a : ℤ) - q1) := by
      have : (i + a + 1 - i : ℕ) = a + 1 := by omega
      rw [this] at p0; push_cast at p0; simpa using p0
    have pc : Even ((c : ℤ) - q2) := by
      have : (i + L - (i + a + 1) : ℕ) = c + 1 := by omega
      rw [this] at p1; push_cast at p1; simpa using p1
    obtain ⟨cL, rfl⟩ : ∃ cL, L = a + c + 2 := ⟨L - a - c - 2, by omega⟩
    interval_cases r
    · rw [(coef_two _ _ _ _ _ _).1, (coef_two _ _ _ _ _ _).1, W_two]
      simp only [merged, prev, pos, chg]; simp only [List.length_cons, List.length_nil]
      norm_num [W_one, e1, e2]
      have hg := gauge_merge c a q2 q1 ⟨bj.2.1, bj.2.2⟩ ⟨bi.2.1, bi.2.2⟩ pc pa (i + a + 1 + 1) (i + 1)
        (by obtain ⟨k, hk⟩ := hL; exact ⟨i + k + 1, by omega⟩)
      rw [show a + c + 1 = c + a + 1 by ring]
      linear_combination (-1 : ℚ) ^ i * hg
    · rw [(coef_two _ _ _ _ _ _).2, (coef_two _ _ _ _ _ _).2, W_two]
      simp only [merged, prev, pos, chg]; simp only [List.length_cons, List.length_nil]
      norm_num [W_one, e1, e2]
      have hg := gauge_merge a c q1 q2 ⟨bi.2.1, bi.2.2⟩ ⟨bj.2.1, bj.2.2⟩ pa pc (i + 1) (i + a + 1 + 1)
        ⟨i + a + 2, by omega⟩
      linear_combination (-1 : ℚ) ^ (i + a + 1 + 1) * hg

/-- change of basis on three-hole states -/
lemma coef_rel_three (L : ℕ) (hL : Even L) (s : St) (hs : valid L s) (h3 : s.length = 3)
    (r : ℕ) (hr : r < 3) :
    coef L paperAmp s r * W L s = coef L amp1 s r * W L (merged s r) := by
  obtain ⟨hne, hch, hb, hpar⟩ := hs
  match s, h3, hch, hb, hpar with
  | [(h1, q1), (h2, q2), (h3, q3)], _, hch, hb, hpar =>
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have b1 := hb (h1, q1) (by simp)
    have b2 := hb (h2, q2) (by simp)
    have b3 := hb (h3, q3) (by simp)
    have p0 := hpar 0 (by simp)
    have p1 := hpar 1 (by simp)
    have p2 := hpar 2 (by simp)
    simp only [csize, pos, chg, List.getD_eq_getElem?_getD] at p0 p1 p2
    norm_num at p0 p1 p2
    simp at b1 b2 b3 hch
    obtain ⟨a, rfl⟩ : ∃ a, h2 = h1 + a + 1 := ⟨h2 - h1 - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, h3 = h1 + a + b + 2 := ⟨h3 - h1 - a - 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, L = a + b + c + 3 := ⟨L - a - b - 3, by omega⟩
    have e1 : h1 + (a + b + c + 3) - (h1 + a + b + 2) - 1 = c := by omega
    have e2 : h1 + a + 1 - h1 - 1 = a := by omega
    have e3 : h1 + a + b + 2 - (h1 + a + 1) - 1 = b := by omega
    have e3' : h1 + a + b + 1 - (h1 + a) - 1 = b := by omega
    have pa : Even ((a : ℤ) - q1) := by
      have : (h1 + a + 1 - h1 : ℕ) = a + 1 := by omega
      rw [this] at p0; push_cast at p0; simpa using p0
    have pb : Even ((b : ℤ) - q2) := by
      have : (h1 + a + b + 2 - (h1 + a + 1) : ℕ) = b + 1 := by omega
      rw [this] at p1; push_cast at p1; simpa using p1
    have pc : Even ((c : ℤ) - q3) := by
      have : (h1 + (a + b + c + 3) - (h1 + a + b + 2) : ℕ) = c + 1 := by omega
      rw [this] at p2; push_cast at p2; simpa using p2
    have B1 : -1 ≤ q1 ∧ q1 ≤ 1 := ⟨b1.2.1, b1.2.2⟩
    have B2 : -1 ≤ q2 ∧ q2 ≤ 1 := ⟨b2.2.1, b2.2.2⟩
    have B3 : -1 ≤ q3 ∧ q3 ≤ 1 := ⟨b3.2.1, b3.2.2⟩
    obtain ⟨k, hk⟩ := hL
    interval_cases r
    · rw [(coef_three _ _ _ _ _ _ _ _).1, (coef_three _ _ _ _ _ _ _ _).1, W_three]
      simp only [merged, prev, pos, chg]; simp only [List.length_cons, List.length_nil]
      norm_num [W_two, e1, e2, e3]
      have e4 : h1 + a + 1 + (a + b + c + 3) - (h1 + a + b + 2) - 1 = c + a + 1 := by omega
      rw [e4]; try rw [e3']
      have hg := gauge_merge c a q3 q1 B3 B1 pc pa (h1 + a + b + 2 + 1) (h1 + 1)
        ⟨h1 + k + 1, by omega⟩
      linear_combination (-1 : ℚ) ^ h1 * w b q2 (h1 + a + 1 + 1) * hg
    · rw [(coef_three _ _ _ _ _ _ _ _).2.1, (coef_three _ _ _ _ _ _ _ _).2.1, W_three]
      simp only [merged, prev, pos, chg]; simp only [List.length_cons, List.length_nil]
      norm_num [W_two, e1, e2, e3]
      have e4 : h1 + a + b + 2 - h1 - 1 = a + b + 1 := by omega
      rw [e4]; try rw [e3']
      have hg := gauge_merge a b q1 q2 B1 B2 pa pb (h1 + 1) (h1 + a + 1 + 1) ⟨h1 + a + 2, by omega⟩
      linear_combination (-1 : ℚ) ^ (h1 + a + 1 + 1) * w c q3 (h1 + a + b + 2 + 1) * hg
    · rw [(coef_three _ _ _ _ _ _ _ _).2.2, (coef_three _ _ _ _ _ _ _ _).2.2, W_three]
      simp only [merged, prev, pos, chg]; simp only [List.length_cons, List.length_nil]
      norm_num [W_two, e1, e2, e3]
      have e4 : h1 + (a + b + c + 3) - (h1 + a + 1) - 1 = b + c + 1 := by omega
      rw [e4]; try rw [e3']
      have hg := gauge_merge b c q2 q3 B2 B3 pb pc (h1 + a + 1 + 1) (h1 + a + b + 2 + 1)
        ⟨h1 + a + b + 3, by omega⟩
      linear_combination (-1 : ℚ) ^ (h1 + a + b + 2 + 2) * w a q1 (h1 + 1) * hg

end SS
namespace SS
open Finset

/-- the change of basis: |t> ↦ W(t)|t> -/
noncomputable def G (L : ℕ) : (St →₀ ℚ) →ₗ[ℚ] (St →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun t => W L t • Finsupp.single t (1 : ℚ))

noncomputable def Ginv (L : ℕ) : (St →₀ ℚ) →ₗ[ℚ] (St →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun t => (W L t)⁻¹ • Finsupp.single t (1 : ℚ))

lemma G_single (L : ℕ) (t : St) (c : ℚ) :
    G L (Finsupp.single t c) = (c * W L t) • Finsupp.single t 1 := by
  simp [G, Finsupp.linearCombination_single, smul_smul]

lemma Ginv_G (L : ℕ) (x : St →₀ ℚ) : Ginv L (G L x) = x := by
  have : (Ginv L).comp (G L) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro t c
    simp only [LinearMap.comp_apply, LinearMap.id_apply, G_single, map_smul, Ginv,
      Finsupp.linearCombination_single, smul_smul]
    rw [one_mul, mul_inv_cancel_right₀ (W_ne_zero L t), Finsupp.smul_single, smul_eq_mul,
      mul_one]
  exact congrArg (fun f => f x) this

lemma G_apply (L : ℕ) (x : St →₀ ℚ) (u : St) : G L x u = x u * W L u := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, add_mul]
  | single t c =>
    rw [G_single, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; simp
    · simp

lemma Q_single (L : ℕ) (amp : ℕ → ℤ → ℕ → ℤ → ℚ) (t : St) (c : ℚ) :
    Q L amp (Finsupp.single t c) = c • qvec L amp t := by
  simp [Q, Finsupp.linearCombination_single]

/-- state-level gauge relation for valid states of two or three holes -/
lemma qvec_gauge (L : ℕ) (hL : Even L) (s : St) (hs : valid L s)
    (h : s.length = 2 ∨ s.length = 3) :
    W L s • qvec L paperAmp s = G L (qvec L amp1 s) := by
  have h2 : ¬ s.length < 2 := by omega
  simp only [qvec, h2, if_false, map_sum, Finset.smul_sum, map_smul, G_single, smul_smul]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hr' := Finset.mem_range.mp hr
  have key : coef L paperAmp s r * W L s = coef L amp1 s r * W L (merged s r) := by
    rcases h with h | h
    · exact coef_rel_two L hL s hs h r (by omega)
    · exact coef_rel_three L hL s hs h r (by omega)
  rw [mul_comm (W L s), key, one_mul]

lemma Q_G_two (L : ℕ) (hL : Even L) (x : St →₀ ℚ)
    (hx : ∀ t ∈ x.support, valid L t ∧ t.length = 2) :
    Q L paperAmp (G L x) = G L (Q L amp1 x) := by
  conv_lhs => rw [← x.sum_single]
  conv_rhs => rw [← x.sum_single]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [G_single, map_smul, Q_single, one_smul, Q_single, map_smul, ← qvec_gauge L hL t (hx t ht).1
    (Or.inl (hx t ht).2), smul_smul]

/-- `Phi ∘ Ginv` kills the paper operator's image of every valid state -/
lemma PhiG_Q_single (L : ℕ) (hL : Even L) (s : St) (hs : valid L s) :
    Phi L (Ginv L (qvec L paperAmp s)) = 0 := by
  by_cases h3 : s.length = 3
  · have hg := qvec_gauge L hL s hs (Or.inr h3)
    have hW := W_ne_zero L s
    have : qvec L paperAmp s = (W L s)⁻¹ • G L (qvec L amp1 s) := by
      rw [← hg, smul_smul, inv_mul_cancel₀ hW, one_smul]
    rw [this, map_smul, Ginv_G, map_smul, Phi_Q_single L s hs, smul_zero]
  · by_cases h2 : s.length < 2
    · simp [qvec, h2]
    · simp only [qvec, h2, if_false, map_sum, map_smul, Ginv, Phi,
        Finsupp.linearCombination_single, smul_eq_mul]
      refine Finset.sum_eq_zero (fun r hr => ?_)
      have hl := merged_length s r (Finset.mem_range.mp hr)
      rw [phi_eq_zero_of_len L _ (by omega)]
      simp

lemma valid_S (L : ℕ) (hL : Even L) (i : ℕ) (hi : i + 1 < L) :
    valid L [(i, (0 : ℤ)), (i + 1, 0)] := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp <;> omega
  · intro r hr
    simp at hr
    obtain ⟨k, hk⟩ := hL
    interval_cases r
    · simp [csize, pos, chg]
    · simp [csize, pos, chg]
      have : i + L - (i + 1) - 1 = 2 * (k - 1) := by omega
      rw [this]; push_cast; exact ⟨(k - 1 : ℕ), by ring⟩

lemma valid_E (L : ℕ) (hL : Even L) (h4 : 4 ≤ L) :
    valid L [(0, (0 : ℤ)), (L - 1, 0)] := by
  refine ⟨by simp, by simp; omega, ?_, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp <;> omega
  · intro r hr
    simp at hr
    obtain ⟨k, hk⟩ := hL
    interval_cases r
    · simp [csize, pos, chg]
      have : L - 1 - 1 = 2 * (k - 1) := by omega
      rw [this]; push_cast; exact ⟨(k - 1 : ℕ), by ring⟩
    · simp [csize, pos, chg]
      have : L - (L - 1) - 1 = 0 := by omega
      rw [this]; simp

lemma psi_support (L : ℕ) (hL : Even L) (h4 : 4 ≤ L) :
    ∀ t ∈ (psi L).support, valid L t ∧ t.length = 2 := by
  intro t ht
  by_contra hc
  have hS : ∀ i ∈ Finset.range (L - 1), t ≠ [(i, (0 : ℤ)), (i + 1, 0)] := by
    intro i hi he; apply hc; subst he
    exact ⟨valid_S L hL i (by simp at hi; omega), rfl⟩
  have hE : t ≠ [(0, (0 : ℤ)), (L - 1, 0)] := by
    intro he; apply hc; subst he; exact ⟨valid_E L hL h4, rfl⟩
  rw [Finsupp.mem_support_iff] at ht
  apply ht
  simp only [psi, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  rw [if_neg (Ne.symm hE), Finset.sum_eq_zero (fun i hi => by rw [if_neg (Ne.symm (hS i hi))]; simp)]
  simp

lemma Phi_Q_supported (L : ℕ) (x : St →₀ ℚ) (hx : ∀ t ∈ x.support, valid L t) :
    Phi L (Q L amp1 x) = 0 := by
  conv_lhs => rw [← x.sum_single]
  simp only [Finsupp.sum, map_sum, Q_single, map_smul, smul_eq_mul]
  exact Finset.sum_eq_zero (fun t ht => by rw [Phi_Q_single L t (hx t ht), mul_zero])

lemma PhiG_Q_supported (L : ℕ) (hL : Even L) (x : St →₀ ℚ) (hx : ∀ t ∈ x.support, valid L t) :
    Phi L (Ginv L (Q L paperAmp x)) = 0 := by
  conv_lhs => rw [← x.sum_single]
  simp only [Finsupp.sum, map_sum, Q_single, map_smul, smul_eq_mul]
  exact Finset.sum_eq_zero (fun t ht => by rw [PhiG_Q_single L hL t (hx t ht), mul_zero])

/-- **Main theorem, plain (gauge-fixed) operator.** For every even `L ≥ 4` the vector `ψ`
is a nonzero `Q̄`-closed combination of valid two-hole states that is not `Q̄` of any
combination of valid states. -/
theorem main_plain (L : ℕ) (hL : Even L) (h4 : 4 ≤ L) :
    (∀ t ∈ (psi L).support, valid L t) ∧ psi L ≠ 0 ∧ Q L amp1 (psi L) = 0 ∧
      ∀ x : St →₀ ℚ, (∀ t ∈ x.support, valid L t) → Q L amp1 x ≠ psi L := by
  have hP : Phi L (psi L) ≠ 0 := by
    rw [Phi_psi L hL h4]
    have : (4 : ℚ) ≤ L := by exact_mod_cast h4
    nlinarith
  refine ⟨fun t ht => (psi_support L hL h4 t ht).1, ?_, Q_psi L hL h4, ?_⟩
  · intro h; apply hP; rw [h, map_zero]
  · intro x hx he; apply hP; rw [← he, Phi_Q_supported L x hx]

/-- **Main theorem, the paper's amplitudes.** With the binomial amplitudes `paperAmp`
(sign-repaired), `ψp = G ψ` has the same properties. -/
theorem main_paper (L : ℕ) (hL : Even L) (h4 : 4 ≤ L) :
    (∀ t ∈ (G L (psi L)).support, valid L t ∧ t.length = 2) ∧ G L (psi L) ≠ 0 ∧
      Q L paperAmp (G L (psi L)) = 0 ∧
      ∀ x : St →₀ ℚ, (∀ t ∈ x.support, valid L t) → Q L paperAmp x ≠ G L (psi L) := by
  have hP : Phi L (psi L) ≠ 0 := by
    rw [Phi_psi L hL h4]
    have : (4 : ℚ) ≤ L := by exact_mod_cast h4
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hsub : (G L (psi L)).support ⊆ (psi L).support := by
      intro u hu
      rw [Finsupp.mem_support_iff, G_apply] at hu
      rw [Finsupp.mem_support_iff]
      intro h0; apply hu; rw [h0, zero_mul]
    exact psi_support L hL h4 t (hsub ht)
  · intro h; apply hP; rw [← Ginv_G L (psi L), h, map_zero, map_zero]
  · rw [Q_G_two L hL _ (psi_support L hL h4), Q_psi L hL h4, map_zero]
  · intro x hx he; apply hP
    rw [← Ginv_G L (psi L), ← he, PhiG_Q_supported L hL x hx]

end SS
namespace SS
open Finset

/-- the dual functional on four-hole states: it depends only on the charges -/
def phcZ (q0 q1 q2 q3 : ℤ) : ℤ :=
  if q0 = 0 ∧ q1 = 0 ∧ q2 = 0 ∧ q3 = 0 then 1
  else if q0 = 1 ∧ q1 = 0 ∧ q2 = 0 ∧ q3 = -1 then -2 else 0

def phc (q0 q1 q2 q3 : ℤ) : ℚ := (phcZ q0 q1 q2 q3 : ℚ)

def phi4 : St → ℚ
  | [(_, q0), (_, q1), (_, q2), (_, q3)] => phc q0 q1 q2 q3
  | _ => 0

def amcZ (q1 q2 : ℤ) : ℤ := if -1 ≤ q1 + q2 + 1 ∧ q1 + q2 + 1 ≤ 1 then 1 else 0
def sgZ (q : ℤ) : ℤ := if q = 0 then 1 else -1

lemma amp1_eq (s1 s2 : ℕ) (q1 q2 : ℤ) : amp1 s1 q1 s2 q2 = (amcZ q1 q2 : ℚ) := by
  unfold amp1 amcZ; split_ifs <;> simp

lemma chargeZ : ∀ q1 ∈ ({-1, 0, 1} : Finset ℤ), ∀ q2 ∈ ({-1, 0, 1} : Finset ℤ),
    ∀ q3 ∈ ({-1, 0, 1} : Finset ℤ), ∀ q4 ∈ ({-1, 0, 1} : Finset ℤ),
    ∀ q5 ∈ ({-1, 0, 1} : Finset ℤ),
    amcZ q5 q1 * phcZ q2 q3 q4 (q5 + q1 + 1)
    + sgZ q1 * amcZ q1 q2 * phcZ (q1 + q2 + 1) q3 q4 q5
    + sgZ q1 * sgZ q2 * amcZ q2 q3 * phcZ q1 (q2 + q3 + 1) q4 q5
    + sgZ q1 * sgZ q2 * sgZ q3 * amcZ q3 q4 * phcZ q1 q2 (q3 + q4 + 1) q5
    + sgZ q1 * sgZ q2 * sgZ q3 * sgZ q4 * amcZ q4 q5 * phcZ q1 q2 q3 (q4 + q5 + 1) = 0 := by
  decide

lemma pow_sg (a : ℕ) (q : ℤ) (h : Even ((a : ℤ) - q)) (hq : q = 0 ∨ q = 1 ∨ q = -1) :
    (-1 : ℚ) ^ a = (sgZ q : ℚ) := by
  rcases par_of a q h hq with ⟨rfl, he⟩ | ⟨hne, ho⟩
  · rw [neg1pow_even he]; simp [sgZ]
  · rw [neg1pow_odd ho]; simp [sgZ, hne]

noncomputable def Phi4 : (St →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ phi4

lemma phi4_eq_zero_of_len (t : St) (h : t.length ≠ 4) : phi4 t = 0 := by
  match t, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | [_, _, _, _], h => simp at h
  | _ :: _ :: _ :: _ :: _ :: _, _ => rfl

lemma Phi4_qvec_eq (L : ℕ) (amp : ℕ → ℤ → ℕ → ℤ → ℚ) (s : St) (h2 : 2 ≤ s.length) :
    Phi4 (qvec L amp s) = ∑ r ∈ range s.length, coef L amp s r * phi4 (merged s r) := by
  simp [qvec, show ¬ s.length < 2 by omega, Phi4, map_sum, Finsupp.linearCombination_single]

/-- the five-hole identity, at the level of charges -/
lemma core5 (h1 a b c d : ℕ) (q1 q2 q3 q4 q5 : ℤ)
    (h1q : q1 = 0 ∨ q1 = 1 ∨ q1 = -1) (h2q : q2 = 0 ∨ q2 = 1 ∨ q2 = -1)
    (h3q : q3 = 0 ∨ q3 = 1 ∨ q3 = -1) (h4q : q4 = 0 ∨ q4 = 1 ∨ q4 = -1)
    (h5q : q5 = 0 ∨ q5 = 1 ∨ q5 = -1)
    (pa : Even ((a : ℤ) - q1)) (pb : Even ((b : ℤ) - q2)) (pc : Even ((c : ℤ) - q3))
    (pd : Even ((d : ℤ) - q4)) (s1 s2 s3 s4 s5 : ℕ) :
    (-1 : ℚ) ^ h1 * amp1 s5 q5 s1 q1 * phc q2 q3 q4 (q5 + q1 + 1)
    + (-1 : ℚ) ^ (h1 + a + 1 + 1) * amp1 s1 q1 s2 q2 * phc (q1 + q2 + 1) q3 q4 q5
    + (-1 : ℚ) ^ (h1 + a + b + 2 + 2) * amp1 s2 q2 s3 q3 * phc q1 (q2 + q3 + 1) q4 q5
    + (-1 : ℚ) ^ (h1 + a + b + c + 3 + 3) * amp1 s3 q3 s4 q4 * phc q1 q2 (q3 + q4 + 1) q5
    + (-1 : ℚ) ^ (h1 + a + b + c + d + 4 + 4) * amp1 s4 q4 s5 q5 * phc q1 q2 q3 (q4 + q5 + 1)
    = 0 := by
  have hm : ∀ q : ℤ, (q = 0 ∨ q = 1 ∨ q = -1) → q ∈ ({-1, 0, 1} : Finset ℤ) := by
    intro q h; rcases h with rfl | rfl | rfl <;> simp
  have key := chargeZ q1 (hm _ h1q) q2 (hm _ h2q) q3 (hm _ h3q) q4 (hm _ h4q) q5 (hm _ h5q)
  have key' := congrArg (fun z : ℤ => (z : ℚ)) key
  simp only [Int.cast_add, Int.cast_mul, Int.cast_zero] at key'
  simp only [amp1_eq, phc, pow_add, pow_sg a q1 pa h1q, pow_sg b q2 pb h2q, pow_sg c q3 pc h3q,
    pow_sg d q4 pd h4q]
  norm_num
  linear_combination (-1 : ℚ) ^ h1 * key'

end SS
namespace SS
open Finset

lemma Phi4_qvec_five (L : ℕ) (amp : ℕ → ℤ → ℕ → ℤ → ℚ) (h1 h2 h3 h4 h5 : ℕ) (q1 q2 q3 q4 q5 : ℤ) :
    Phi4 (qvec L amp [(h1, q1), (h2, q2), (h3, q3), (h4, q4), (h5, q5)]) =
      (-1 : ℚ) ^ h1 * amp (h1 + L - h5 - 1) q5 (h2 - h1 - 1) q1 * phc q2 q3 q4 (q5 + q1 + 1)
      + (-1 : ℚ) ^ (h2 + 1) * amp (h2 - h1 - 1) q1 (h3 - h2 - 1) q2 * phc (q1 + q2 + 1) q3 q4 q5
      + (-1 : ℚ) ^ (h3 + 2) * amp (h3 - h2 - 1) q2 (h4 - h3 - 1) q3 * phc q1 (q2 + q3 + 1) q4 q5
      + (-1 : ℚ) ^ (h4 + 3) * amp (h4 - h3 - 1) q3 (h5 - h4 - 1) q4 * phc q1 q2 (q3 + q4 + 1) q5
      + (-1 : ℚ) ^ (h5 + 4) * amp (h5 - h4 - 1) q4 (h1 + L - h5 - 1) q5 * phc q1 q2 q3 (q4 + q5 + 1) := by
  rw [Phi4_qvec_eq _ _ _ (by simp)]
  simp [sum_range_succ, coef, merged, prev, pos, chg, csize, phi4]

theorem Phi4_Q_single (L : ℕ) (s : St) (hs : valid L s) : Phi4 (qvec L amp1 s) = 0 := by
  obtain ⟨hne, hch, hb, hpar⟩ := hs
  by_cases h2 : s.length < 2
  · simp [qvec, h2]
  push_neg at h2
  by_cases h5 : s.length = 5
  · match s, h5, hch, hb, hpar with
    | [(h1, q1), (h2, q2), (h3, q3), (h4, q4), (h5, q5)], _, hch, hb, hpar =>
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
      obtain ⟨l12, l23, l34, l45⟩ := hch
      have hq : ∀ q : ℤ, -1 ≤ q → q ≤ 1 → q = 0 ∨ q = 1 ∨ q = -1 := by intro q h h'; omega
      have b1 := hb (h1, q1) (by simp)
      have b2 := hb (h2, q2) (by simp)
      have b3 := hb (h3, q3) (by simp)
      have b4 := hb (h4, q4) (by simp)
      have b5 := hb (h5, q5) (by simp)
      simp at b1 b2 b3 b4 b5
      have p0 := hpar 0 (by simp)
      have p1 := hpar 1 (by simp)
      have p2 := hpar 2 (by simp)
      have p3 := hpar 3 (by simp)
      simp only [csize, pos, chg, List.getD_eq_getElem?_getD] at p0 p1 p2 p3
      norm_num at p0 p1 p2 p3
      rw [Phi4_qvec_five]
      obtain ⟨a, rfl⟩ : ∃ a, h2 = h1 + a + 1 := ⟨h2 - h1 - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, h3 = h1 + a + b + 2 := ⟨h3 - h1 - a - 2, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c, h4 = h1 + a + b + c + 3 := ⟨h4 - h1 - a - b - 3, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, h5 = h1 + a + b + c + d + 4 := ⟨h5 - h1 - a - b - c - 4, by omega⟩
      have pa : Even ((a : ℤ) - q1) := by
        have : (h1 + a + 1 - h1 - 1 : ℕ) = a := by omega
        rw [this] at p0; exact p0
      have pb : Even ((b : ℤ) - q2) := by
        have : (h1 + a + b + 2 - (h1 + a + 1) - 1 : ℕ) = b := by omega
        rw [this] at p1; exact p1
      have pc : Even ((c : ℤ) - q3) := by
        have : (h1 + a + b + c + 3 - (h1 + a + b + 2) - 1 : ℕ) = c := by omega
        rw [this] at p2; exact p2
      have pd : Even ((d : ℤ) - q4) := by
        have : (h1 + a + b + c + d + 4 - (h1 + a + b + c + 3) - 1 : ℕ) = d := by omega
        rw [this] at p3; exact p3
      have := core5 h1 a b c d q1 q2 q3 q4 q5 (hq _ b1.2.1 b1.2.2) (hq _ b2.2.1 b2.2.2)
        (hq _ b3.2.1 b3.2.2) (hq _ b4.2.1 b4.2.2) (hq _ b5.2.1 b5.2.2) pa pb pc pd
        a b c d (h1 + L - (h1 + a + b + c + d + 4) - 1)
      have ea : h1 + a + 1 - h1 - 1 = a := by omega
      have eb : h1 + a + b + 2 - (h1 + a + 1) - 1 = b := by omega
      have ec : h1 + a + b + c + 3 - (h1 + a + b + 2) - 1 = c := by omega
      have ed : h1 + a + b + c + d + 4 - (h1 + a + b + c + 3) - 1 = d := by omega
      rw [ea, eb, ec, ed]
      convert this using 3 <;> ring_nf
  · rw [Phi4_qvec_eq _ _ _ h2]
    apply sum_eq_zero
    intro r hr
    rw [phi4_eq_zero_of_len, mul_zero]
    rw [merged_length _ _ (mem_range.mp hr)]
    omega

end SS
namespace SS
open Finset

noncomputable abbrev sg1 (t : St) : St →₀ ℚ := Finsupp.single t 1

/-- the four-hole cocycle: four adjacent holes (A), and two hole pairs around a single up
fermion with a down doublet elsewhere (B); coefficient `(-1)^r`, `r` the index of the hole
carrying the long cluster -/
noncomputable def psi4 (L : ℕ) : St →₀ ℚ :=
  (∑ i ∈ range (L - 3), (-1 : ℚ) • sg1 [(i, 0), (i + 1, 0), (i + 2, 0), (i + 3, 0)])
  + (∑ i ∈ range (L - 4), (-1 : ℚ) • sg1 [(i, 0), (i + 1, 1), (i + 3, 0), (i + 4, -1)])
  + sg1 [(0, 0), (L - 3, 0), (L - 2, 0), (L - 1, 0)]
  - sg1 [(0, 0), (1, 0), (L - 2, 0), (L - 1, 0)]
  + sg1 [(0, 0), (1, 0), (2, 0), (L - 1, 0)]
  + sg1 [(0, -1), (L - 4, 0), (L - 3, 1), (L - 1, 0)]
  - sg1 [(0, 0), (1, -1), (L - 3, 0), (L - 2, 1)]
  - sg1 [(1, 0), (2, -1), (L - 2, 0), (L - 1, 1)]
  + sg1 [(0, 1), (2, 0), (3, -1), (L - 1, 0)]

lemma qvec_A (L i : ℕ) :
    qvec L amp1 [(i, 0), (i + 1, 0), (i + 2, 0), (i + 3, 0)] =
      (-1 : ℚ) ^ i • (sg1 [(i + 1, 0), (i + 2, 0), (i + 3, 1)] + sg1 [(i, 1), (i + 2, 0), (i + 3, 0)]
        + sg1 [(i, 0), (i + 1, 1), (i + 3, 0)] + sg1 [(i, 0), (i + 1, 0), (i + 2, 1)]) := by
  simp [qvec, sum_range_succ, coef, merged, prev, pos, chg, amp1, pow_succ, smul_add]

lemma qvec_B (L i : ℕ) :
    qvec L amp1 [(i, 0), (i + 1, 1), (i + 3, 0), (i + 4, -1)] =
      (-1 : ℚ) ^ i • (sg1 [(i + 1, 1), (i + 3, 0), (i + 4, 0)] - sg1 [(i, 0), (i + 1, 1), (i + 3, 0)]) := by
  simp [qvec, sum_range_succ, coef, merged, prev, pos, chg, amp1, pow_succ, smul_sub]
  exact (sub_eq_add_neg _ _).symm

macro "wsimp" : tactic => `(tactic| (
  simp only [qvec, sum_range_succ, coef, merged, prev, pos, chg, amp1, List.length_cons,
    List.length_nil, sg1]
  norm_num [pow_add, pow_mul]))

lemma wrap0 (k : ℕ) : qvec (2 * k + 6) amp1 [(0, 0), (2 * k + 3, 0), (2 * k + 4, 0), (2 * k + 5, 0)] =
    (1 : ℚ) • sg1 [(2 * k + 3, 0), (2 * k + 4, 0), (2 * k + 5, 1)] + (1 : ℚ) • sg1 [(0, 1), (2 * k + 4, 0), (2 * k + 5, 0)] + (1 : ℚ) • sg1 [(0, 0), (2 * k + 3, 1), (2 * k + 5, 0)] + (1 : ℚ) • sg1 [(0, 0), (2 * k + 3, 0), (2 * k + 4, 1)] := by
  wsimp

lemma wrap1 (k : ℕ) : qvec (2 * k + 6) amp1 [(0, 0), (1, 0), (2 * k + 4, 0), (2 * k + 5, 0)] =
    (1 : ℚ) • sg1 [(1, 0), (2 * k + 4, 0), (2 * k + 5, 1)] + (1 : ℚ) • sg1 [(0, 1), (2 * k + 4, 0), (2 * k + 5, 0)] + (1 : ℚ) • sg1 [(0, 0), (1, 1), (2 * k + 5, 0)] + (1 : ℚ) • sg1 [(0, 0), (1, 0), (2 * k + 4, 1)] := by
  wsimp

lemma wrap2 (k : ℕ) : qvec (2 * k + 6) amp1 [(0, 0), (1, 0), (2, 0), (2 * k + 5, 0)] =
    (1 : ℚ) • sg1 [(1, 0), (2, 0), (2 * k + 5, 1)] + (1 : ℚ) • sg1 [(0, 1), (2, 0), (2 * k + 5, 0)] + (1 : ℚ) • sg1 [(0, 0), (1, 1), (2 * k + 5, 0)] + (1 : ℚ) • sg1 [(0, 0), (1, 0), (2, 1)] := by
  wsimp

lemma wrap3 (k : ℕ) : qvec (2 * k + 6) amp1 [(0, -1), (2 * k + 2, 0), (2 * k + 3, 1), (2 * k + 5, 0)] =
    (1 : ℚ) • sg1 [(2 * k + 2, 0), (2 * k + 3, 1), (2 * k + 5, 0)] + (-1 : ℚ) • sg1 [(0, 0), (2 * k + 3, 1), (2 * k + 5, 0)] := by
  wsimp

lemma wrap4 (k : ℕ) : qvec (2 * k + 6) amp1 [(0, 0), (1, -1), (2 * k + 3, 0), (2 * k + 4, 1)] =
    (1 : ℚ) • sg1 [(0, 0), (2 * k + 3, 0), (2 * k + 4, 1)] + (-1 : ℚ) • sg1 [(0, 0), (1, 0), (2 * k + 4, 1)] := by
  wsimp

lemma wrap5 (k : ℕ) : qvec (2 * k + 6) amp1 [(1, 0), (2, -1), (2 * k + 4, 0), (2 * k + 5, 1)] =
    (-1 : ℚ) • sg1 [(1, 0), (2 * k + 4, 0), (2 * k + 5, 1)] + (1 : ℚ) • sg1 [(1, 0), (2, 0), (2 * k + 5, 1)] := by
  wsimp

lemma wrap6 (k : ℕ) : qvec (2 * k + 6) amp1 [(0, 1), (2, 0), (3, -1), (2 * k + 5, 0)] =
    (-1 : ℚ) • sg1 [(0, 1), (2, 0), (2 * k + 5, 0)] + (1 : ℚ) • sg1 [(0, 1), (2, 0), (3, 0)] := by
  wsimp


end SS
namespace SS
open Finset

lemma tele4 {M : Type*} [AddCommGroup M] [Module ℚ M] (Y U V : ℕ → M) (n : ℕ) :
    ∑ i ∈ range (n + 1), (-1 : ℚ) • ((-1 : ℚ) ^ i • (Y (i + 1) + U i + V i + Y i))
    + ∑ i ∈ range n, (-1 : ℚ) • ((-1 : ℚ) ^ i • (U (i + 1) - V i))
    = -(Y 0 - (-1 : ℚ) ^ (n + 1) • Y (n + 1)) - U 0 - (-1 : ℚ) ^ n • V n := by
  have hY := telescope Y (n + 1)
  have hU := telescope U n
  have h1 : ∑ i ∈ range (n + 1), (-1 : ℚ) • ((-1 : ℚ) ^ i • (Y (i + 1) + U i + V i + Y i))
      = -(∑ i ∈ range (n + 1), (-1 : ℚ) ^ i • (Y (i + 1) + Y i))
        - (∑ i ∈ range n, (-1 : ℚ) ^ i • U i) - (-1 : ℚ) ^ n • U n
        - (∑ i ∈ range n, (-1 : ℚ) ^ i • V i) - (-1 : ℚ) ^ n • V n := by
    rw [sum_range_succ (fun i => (-1 : ℚ) • ((-1 : ℚ) ^ i • (Y (i + 1) + U i + V i + Y i))),
      sum_range_succ (fun i => (-1 : ℚ) ^ i • (Y (i + 1) + Y i))]
    simp only [smul_add, neg_smul, one_smul, sum_add_distrib, sum_neg_distrib]
    abel
  have h2 : ∑ i ∈ range n, (-1 : ℚ) • ((-1 : ℚ) ^ i • (U (i + 1) - V i))
      = -(∑ i ∈ range n, (-1 : ℚ) ^ i • U (i + 1)) + ∑ i ∈ range n, (-1 : ℚ) ^ i • V i := by
    simp only [smul_sub, neg_smul, one_smul, sum_sub_distrib, sum_neg_distrib]
    abel
  have h3 : ∑ i ∈ range n, (-1 : ℚ) ^ i • (U (i + 1) + U i)
      = ∑ i ∈ range n, (-1 : ℚ) ^ i • U (i + 1) + ∑ i ∈ range n, (-1 : ℚ) ^ i • U i := by
    simp only [smul_add, sum_add_distrib]
  rw [h1, h2, hY]
  rw [h3] at hU
  have : ∑ i ∈ range n, (-1 : ℚ) ^ i • U (i + 1) =
      U 0 - (-1 : ℚ) ^ n • U n - ∑ i ∈ range n, (-1 : ℚ) ^ i • U i := by
    rw [← hU]; abel
  rw [this]
  abel

theorem Q_psi4 (L : ℕ) (hL : Even L) (h6 : 6 ≤ L) : Q L amp1 (psi4 L) = 0 := by
  obtain ⟨k, hk⟩ := hL
  obtain ⟨m, rfl⟩ : ∃ m, L = 2 * m + 6 := ⟨k - 3, by omega⟩
  have e1 : 2 * m + 6 - 3 = 2 * m + 2 + 1 := by omega
  have e2 : 2 * m + 6 - 4 = 2 * m + 2 := by omega
  have e3 : 2 * m + 6 - 2 = 2 * m + 4 := by omega
  have e4 : 2 * m + 6 - 1 = 2 * m + 5 := by omega
  have e5 : 2 * m + 6 - 3 = 2 * m + 3 := by omega
  simp only [psi4, e1, e2, e3, e4, map_add, map_sub, map_sum, map_smul, Q_single, one_smul]
  rw [show 2 * m + 2 + 1 = 2 * m + 3 by ring]
  rw [wrap0, wrap1, wrap2, wrap3, wrap4, wrap5, wrap6]
  simp only [qvec_A, qvec_B]
  rw [show 2 * m + 3 = 2 * m + 2 + 1 by ring]
  rw [tele4 (fun i => sg1 [(i, 0), (i + 1, 0), (i + 2, 1)]) (fun i => sg1 [(i, 1), (i + 2, 0), (i + 3, 0)])
    (fun i => sg1 [(i, 0), (i + 1, 1), (i + 3, 0)]) (2 * m + 2)]
  have ev : (-1 : ℚ) ^ (2 * m + 2) = 1 := by rw [pow_add, pow_mul]; norm_num
  have od : (-1 : ℚ) ^ (2 * m + 2 + 1) = -1 := by rw [pow_succ, ev]; norm_num
  rw [ev, od]
  simp only [one_smul, neg_smul, zero_add, sg1]
  norm_num
  simp only [show 2 * m + 2 + 1 = 2 * m + 3 by ring, show 2 * m + 3 + 1 = 2 * m + 4 by ring,
    show 2 * m + 3 + 2 = 2 * m + 5 by ring, show 2 * m + 2 + 3 = 2 * m + 5 by ring]
  abel

end SS
namespace SS
open Finset

theorem Phi4_psi4 (L : ℕ) (hL : Even L) (h6 : 6 ≤ L) :
    Phi4 (psi4 L) = -((L : ℚ) - 4) := by
  obtain ⟨k, hk⟩ := hL
  obtain ⟨m, rfl⟩ : ∃ m, L = 2 * m + 6 := ⟨k - 3, by omega⟩
  have e1 : 2 * m + 6 - 3 = 2 * m + 3 := by omega
  have e2 : 2 * m + 6 - 4 = 2 * m + 2 := by omega
  simp only [psi4, e1, e2, map_add, map_sub, map_sum, map_smul, Phi4, sg1,
    Finsupp.linearCombination_single, smul_eq_mul, phi4, phc, phcZ]
  norm_num
  ring

macro "valid_tac" : tactic => `(tactic| (
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega
  · intro r hr; simp only [List.length_cons, List.length_nil] at hr
    interval_cases r <;> simp [csize, pos, chg, Int.even_iff, Nat.odd_iff, Nat.even_iff] <;> omega))

lemma valid_A (L i : ℕ) (hL : Even L) (hi : i + 3 < L) :
    valid L [(i, (0 : ℤ)), (i + 1, 0), (i + 2, 0), (i + 3, 0)] := by
  obtain ⟨k, hk⟩ := hL; valid_tac

lemma valid_B (L i : ℕ) (hL : Even L) (hi : i + 4 < L) :
    valid L [(i, (0 : ℤ)), (i + 1, 1), (i + 3, 0), (i + 4, -1)] := by
  obtain ⟨k, hk⟩ := hL; valid_tac

lemma psi4_support (L : ℕ) (hL : Even L) (h6 : 6 ≤ L) :
    ∀ t ∈ (psi4 L).support, valid L t ∧ t.length = 4 := by
  intro t ht
  by_contra hc
  have hA : ∀ i ∈ range (L - 3), t ≠ [(i, (0 : ℤ)), (i + 1, 0), (i + 2, 0), (i + 3, 0)] := by
    intro i hi he; apply hc; subst he
    exact ⟨valid_A L i hL (by simp at hi; omega), rfl⟩
  have hB : ∀ i ∈ range (L - 4), t ≠ [(i, (0 : ℤ)), (i + 1, 1), (i + 3, 0), (i + 4, -1)] := by
    intro i hi he; apply hc; subst he
    exact ⟨valid_B L i hL (by simp at hi; omega), rfl⟩
  obtain ⟨k, hk⟩ := hL
  have w : ∀ u : St, u.length = 4 → valid L u → t ≠ u := by
    intro u hu hv he; apply hc; subst he; exact ⟨hv, hu⟩
  have w0 := w [(0, 0), (L - 3, 0), (L - 2, 0), (L - 1, 0)] rfl (by valid_tac)
  have w1 := w [(0, 0), (1, 0), (L - 2, 0), (L - 1, 0)] rfl (by valid_tac)
  have w2 := w [(0, 0), (1, 0), (2, 0), (L - 1, 0)] rfl (by valid_tac)
  have w3 := w [(0, -1), (L - 4, 0), (L - 3, 1), (L - 1, 0)] rfl (by valid_tac)
  have w4 := w [(0, 0), (1, -1), (L - 3, 0), (L - 2, 1)] rfl (by valid_tac)
  have w5 := w [(1, 0), (2, -1), (L - 2, 0), (L - 1, 1)] rfl (by valid_tac)
  have w6 := w [(0, 1), (2, 0), (3, -1), (L - 1, 0)] rfl (by valid_tac)
  rw [Finsupp.mem_support_iff] at ht
  apply ht
  simp only [psi4, sg1, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  rw [if_neg (Ne.symm w0), if_neg (Ne.symm w1), if_neg (Ne.symm w2), if_neg (Ne.symm w3),
    if_neg (Ne.symm w4), if_neg (Ne.symm w5), if_neg (Ne.symm w6),
    Finset.sum_eq_zero (fun i hi => by rw [if_neg (Ne.symm (hA i hi))]; simp),
    Finset.sum_eq_zero (fun i hi => by rw [if_neg (Ne.symm (hB i hi))]; simp)]
  simp

lemma Phi4_Q_supported (L : ℕ) (x : St →₀ ℚ) (hx : ∀ t ∈ x.support, valid L t) :
    Phi4 (Q L amp1 x) = 0 := by
  conv_lhs => rw [← x.sum_single]
  simp only [Finsupp.sum, map_sum, Q_single, map_smul, smul_eq_mul]
  exact Finset.sum_eq_zero (fun t ht => by rw [Phi4_Q_single L t (hx t ht), mul_zero])

/-- **Four-hole family, plain operator.** For every even `L ≥ 6`, `psi4` is a nonzero
`Q̄`-closed combination of valid four-hole states that is not `Q̄` of any combination of
valid states. -/
theorem main_plain4 (L : ℕ) (hL : Even L) (h6 : 6 ≤ L) :
    (∀ t ∈ (psi4 L).support, valid L t ∧ t.length = 4) ∧ psi4 L ≠ 0 ∧ Q L amp1 (psi4 L) = 0 ∧
      ∀ x : St →₀ ℚ, (∀ t ∈ x.support, valid L t) → Q L amp1 x ≠ psi4 L := by
  have hP : Phi4 (psi4 L) ≠ 0 := by
    rw [Phi4_psi4 L hL h6]
    have : (6 : ℚ) ≤ L := by exact_mod_cast h6
    intro h; linarith
  refine ⟨psi4_support L hL h6, ?_, Q_psi4 L hL h6, ?_⟩
  · intro h; apply hP; rw [h, map_zero]
  · intro x hx he; apply hP; rw [← he, Phi4_Q_supported L x hx]

end SS
namespace SS
open Finset
set_option linter.unusedSimpArgs false
lemma W_5 (L h0 h1 h2 h3 h4 : ℕ) (c0 c1 c2 c3 c4 : ℤ) :
    W L [(h0, c0), (h1, c1), (h2, c2), (h3, c3), (h4, c4)] =
      w (h1 - h0 - 1) c0 (h0 + 1) * w (h2 - h1 - 1) c1 (h1 + 1) * w (h3 - h2 - 1) c2 (h2 + 1) * w (h4 - h3 - 1) c3 (h3 + 1) * w (h0 + L - h4 - 1) c4 (h4 + 1) := by
  simp [W, prod_range_succ, csize, pos, chg]

lemma W_4 (L h0 h1 h2 h3 : ℕ) (c0 c1 c2 c3 : ℤ) :
    W L [(h0, c0), (h1, c1), (h2, c2), (h3, c3)] =
      w (h1 - h0 - 1) c0 (h0 + 1) * w (h2 - h1 - 1) c1 (h1 + 1) * w (h3 - h2 - 1) c2 (h2 + 1) * w (h0 + L - h3 - 1) c3 (h3 + 1) := by
  simp [W, prod_range_succ, csize, pos, chg]

lemma W_3 (L h0 h1 h2 : ℕ) (c0 c1 c2 : ℤ) :
    W L [(h0, c0), (h1, c1), (h2, c2)] =
      w (h1 - h0 - 1) c0 (h0 + 1) * w (h2 - h1 - 1) c1 (h1 + 1) * w (h0 + L - h2 - 1) c2 (h2 + 1) := by
  simp [W, prod_range_succ, csize, pos, chg]

lemma rel4_0 (x0 a0 a1 a2 a3 k : ℕ) (q0 q1 q2 q3 : ℤ)
    (hk : a0 + a1 + a2 + a3 + 4 = k + k) (Bp : -1 ≤ q3 ∧ q3 ≤ 1) (Br : -1 ≤ q0 ∧ q0 ≤ 1) (Pp : Even ((a3 : ℤ) - q3)) (Pr : Even ((a0 : ℤ) - q0)) :
    coef (a0 + a1 + a2 + a3 + 4) paperAmp [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] 0 * W (a0 + a1 + a2 + a3 + 4) [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] =
      coef (a0 + a1 + a2 + a3 + 4) amp1 [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] 0 * W (a0 + a1 + a2 + a3 + 4) (merged [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] 0) := by
  have e0 : x0 + a0 + 1 - (x0) - 1 = a0 := by omega
  have e1 : x0 + a0 + a1 + 2 - (x0 + a0 + 1) - 1 = a1 := by omega
  have e2 : x0 + a0 + a1 + a2 + 3 - (x0 + a0 + a1 + 2) - 1 = a2 := by omega
  have e3 : x0 + (a0 + a1 + a2 + a3 + 4) - (x0 + a0 + a1 + a2 + 3) - 1 = a3 := by omega
  have e4 : x0 + a0 + a1 + a2 + a3 + 4 - (x0 + a0 + a1 + a2 + 3) - 1 = a3 := by omega
  have e5 : x0 + a0 + 1 + (a0 + a1 + a2 + a3 + 4) - (x0 + a0 + a1 + a2 + 3) - 1 = a3 + a0 + 1 := by omega
  have hg := gauge_merge a3 a0 q3 q0 Bp Br Pp Pr (x0 + a0 + a1 + a2 + 3 + 1) (x0 + 1) ⟨x0 + k + 1, by omega⟩
  rw [W_4]
  simp only [merged, prev, List.length_cons, List.length_nil, List.set, List.eraseIdx, coef, pos, chg, csize, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.getElem?_nil, Option.getD_none, Nat.add_one_sub_one, Nat.reduceAdd, Nat.reduceSub, if_true, if_false, Nat.succ_ne_zero, OfNat.ofNat_ne_zero, ite_true, ite_false]
  rw [W_3]
  simp only [e0, e1, e2, e3, e4, e5, Prod.fst, Prod.snd]
  linear_combination (-1 : ℚ) ^ (x0 + 0) * w a1 q1 (x0 + a0 + 1 + 1) * w a2 q2 (x0 + a0 + a1 + 2 + 1) * hg

lemma rel4_1 (x0 a0 a1 a2 a3 k : ℕ) (q0 q1 q2 q3 : ℤ)
    (hk : a0 + a1 + a2 + a3 + 4 = k + k) (Bp : -1 ≤ q0 ∧ q0 ≤ 1) (Br : -1 ≤ q1 ∧ q1 ≤ 1) (Pp : Even ((a0 : ℤ) - q0)) (Pr : Even ((a1 : ℤ) - q1)) :
    coef (a0 + a1 + a2 + a3 + 4) paperAmp [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] 1 * W (a0 + a1 + a2 + a3 + 4) [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] =
      coef (a0 + a1 + a2 + a3 + 4) amp1 [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] 1 * W (a0 + a1 + a2 + a3 + 4) (merged [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] 1) := by
  have e0 : x0 + a0 + 1 - (x0) - 1 = a0 := by omega
  have e1 : x0 + a0 + a1 + 2 - (x0 + a0 + 1) - 1 = a1 := by omega
  have e2 : x0 + a0 + a1 + a2 + 3 - (x0 + a0 + a1 + 2) - 1 = a2 := by omega
  have e3 : x0 + (a0 + a1 + a2 + a3 + 4) - (x0 + a0 + a1 + a2 + 3) - 1 = a3 := by omega
  have e4 : x0 + a0 + a1 + a2 + a3 + 4 - (x0 + a0 + a1 + a2 + 3) - 1 = a3 := by omega
  have e5 : x0 + a0 + a1 + 2 - (x0) - 1 = a0 + a1 + 1 := by omega
  have hg := gauge_merge a0 a1 q0 q1 Bp Br Pp Pr (x0 + 1) (x0 + a0 + 1 + 1) ⟨x0 + a0 + 2, by omega⟩
  rw [W_4]
  simp only [merged, prev, List.length_cons, List.length_nil, List.set, List.eraseIdx, coef, pos, chg, csize, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.getElem?_nil, Option.getD_none, Nat.add_one_sub_one, Nat.reduceAdd, Nat.reduceSub, if_true, if_false, Nat.succ_ne_zero, OfNat.ofNat_ne_zero, ite_true, ite_false]
  rw [W_3]
  simp only [e0, e1, e2, e3, e4, e5, Prod.fst, Prod.snd]
  linear_combination (-1 : ℚ) ^ (x0 + a0 + 1 + 1) * w a2 q2 (x0 + a0 + a1 + 2 + 1) * w a3 q3 (x0 + a0 + a1 + a2 + 3 + 1) * hg

lemma rel4_2 (x0 a0 a1 a2 a3 k : ℕ) (q0 q1 q2 q3 : ℤ)
    (hk : a0 + a1 + a2 + a3 + 4 = k + k) (Bp : -1 ≤ q1 ∧ q1 ≤ 1) (Br : -1 ≤ q2 ∧ q2 ≤ 1) (Pp : Even ((a1 : ℤ) - q1)) (Pr : Even ((a2 : ℤ) - q2)) :
    coef (a0 + a1 + a2 + a3 + 4) paperAmp [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] 2 * W (a0 + a1 + a2 + a3 + 4) [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] =
      coef (a0 + a1 + a2 + a3 + 4) amp1 [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] 2 * W (a0 + a1 + a2 + a3 + 4) (merged [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] 2) := by
  have e0 : x0 + a0 + 1 - (x0) - 1 = a0 := by omega
  have e1 : x0 + a0 + a1 + 2 - (x0 + a0 + 1) - 1 = a1 := by omega
  have e2 : x0 + a0 + a1 + a2 + 3 - (x0 + a0 + a1 + 2) - 1 = a2 := by omega
  have e3 : x0 + (a0 + a1 + a2 + a3 + 4) - (x0 + a0 + a1 + a2 + 3) - 1 = a3 := by omega
  have e4 : x0 + a0 + a1 + a2 + a3 + 4 - (x0 + a0 + a1 + a2 + 3) - 1 = a3 := by omega
  have e5 : x0 + a0 + a1 + a2 + 3 - (x0 + a0 + 1) - 1 = a1 + a2 + 1 := by omega
  have hg := gauge_merge a1 a2 q1 q2 Bp Br Pp Pr (x0 + a0 + 1 + 1) (x0 + a0 + a1 + 2 + 1) ⟨x0 + a0 + 1 + a1 + 2, by omega⟩
  rw [W_4]
  simp only [merged, prev, List.length_cons, List.length_nil, List.set, List.eraseIdx, coef, pos, chg, csize, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.getElem?_nil, Option.getD_none, Nat.add_one_sub_one, Nat.reduceAdd, Nat.reduceSub, if_true, if_false, Nat.succ_ne_zero, OfNat.ofNat_ne_zero, ite_true, ite_false]
  rw [W_3]
  simp only [e0, e1, e2, e3, e4, e5, Prod.fst, Prod.snd]
  linear_combination (-1 : ℚ) ^ (x0 + a0 + a1 + 2 + 2) * w a0 q0 (x0 + 1) * w a3 q3 (x0 + a0 + a1 + a2 + 3 + 1) * hg

lemma rel4_3 (x0 a0 a1 a2 a3 k : ℕ) (q0 q1 q2 q3 : ℤ)
    (hk : a0 + a1 + a2 + a3 + 4 = k + k) (Bp : -1 ≤ q2 ∧ q2 ≤ 1) (Br : -1 ≤ q3 ∧ q3 ≤ 1) (Pp : Even ((a2 : ℤ) - q2)) (Pr : Even ((a3 : ℤ) - q3)) :
    coef (a0 + a1 + a2 + a3 + 4) paperAmp [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] 3 * W (a0 + a1 + a2 + a3 + 4) [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] =
      coef (a0 + a1 + a2 + a3 + 4) amp1 [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] 3 * W (a0 + a1 + a2 + a3 + 4) (merged [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3)] 3) := by
  have e0 : x0 + a0 + 1 - (x0) - 1 = a0 := by omega
  have e1 : x0 + a0 + a1 + 2 - (x0 + a0 + 1) - 1 = a1 := by omega
  have e2 : x0 + a0 + a1 + a2 + 3 - (x0 + a0 + a1 + 2) - 1 = a2 := by omega
  have e3 : x0 + (a0 + a1 + a2 + a3 + 4) - (x0 + a0 + a1 + a2 + 3) - 1 = a3 := by omega
  have e4 : x0 + a0 + a1 + a2 + a3 + 4 - (x0 + a0 + a1 + a2 + 3) - 1 = a3 := by omega
  have e5 : x0 + (a0 + a1 + a2 + a3 + 4) - (x0 + a0 + a1 + 2) - 1 = a2 + a3 + 1 := by omega
  have hg := gauge_merge a2 a3 q2 q3 Bp Br Pp Pr (x0 + a0 + a1 + 2 + 1) (x0 + a0 + a1 + a2 + 3 + 1) ⟨x0 + a0 + a1 + 2 + a2 + 2, by omega⟩
  rw [W_4]
  simp only [merged, prev, List.length_cons, List.length_nil, List.set, List.eraseIdx, coef, pos, chg, csize, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.getElem?_nil, Option.getD_none, Nat.add_one_sub_one, Nat.reduceAdd, Nat.reduceSub, if_true, if_false, Nat.succ_ne_zero, OfNat.ofNat_ne_zero, ite_true, ite_false]
  rw [W_3]
  simp only [e0, e1, e2, e3, e4, e5, Prod.fst, Prod.snd]
  linear_combination (-1 : ℚ) ^ (x0 + a0 + a1 + a2 + 3 + 3) * w a0 q0 (x0 + 1) * w a1 q1 (x0 + a0 + 1 + 1) * hg

lemma rel5_0 (x0 a0 a1 a2 a3 a4 k : ℕ) (q0 q1 q2 q3 q4 : ℤ)
    (hk : a0 + a1 + a2 + a3 + a4 + 5 = k + k) (Bp : -1 ≤ q4 ∧ q4 ≤ 1) (Br : -1 ≤ q0 ∧ q0 ≤ 1) (Pp : Even ((a4 : ℤ) - q4)) (Pr : Even ((a0 : ℤ) - q0)) :
    coef (a0 + a1 + a2 + a3 + a4 + 5) paperAmp [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] 0 * W (a0 + a1 + a2 + a3 + a4 + 5) [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] =
      coef (a0 + a1 + a2 + a3 + a4 + 5) amp1 [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] 0 * W (a0 + a1 + a2 + a3 + a4 + 5) (merged [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] 0) := by
  have e0 : x0 + a0 + 1 - (x0) - 1 = a0 := by omega
  have e1 : x0 + a0 + a1 + 2 - (x0 + a0 + 1) - 1 = a1 := by omega
  have e2 : x0 + a0 + a1 + a2 + 3 - (x0 + a0 + a1 + 2) - 1 = a2 := by omega
  have e3 : x0 + a0 + a1 + a2 + a3 + 4 - (x0 + a0 + a1 + a2 + 3) - 1 = a3 := by omega
  have e4 : x0 + (a0 + a1 + a2 + a3 + a4 + 5) - (x0 + a0 + a1 + a2 + a3 + 4) - 1 = a4 := by omega
  have e5 : x0 + a0 + a1 + a2 + a3 + a4 + 5 - (x0 + a0 + a1 + a2 + a3 + 4) - 1 = a4 := by omega
  have e6 : x0 + a0 + 1 + (a0 + a1 + a2 + a3 + a4 + 5) - (x0 + a0 + a1 + a2 + a3 + 4) - 1 = a4 + a0 + 1 := by omega
  have hg := gauge_merge a4 a0 q4 q0 Bp Br Pp Pr (x0 + a0 + a1 + a2 + a3 + 4 + 1) (x0 + 1) ⟨x0 + k + 1, by omega⟩
  rw [W_5]
  simp only [merged, prev, List.length_cons, List.length_nil, List.set, List.eraseIdx, coef, pos, chg, csize, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.getElem?_nil, Option.getD_none, Nat.add_one_sub_one, Nat.reduceAdd, Nat.reduceSub, if_true, if_false, Nat.succ_ne_zero, OfNat.ofNat_ne_zero, ite_true, ite_false]
  rw [W_4]
  simp only [e0, e1, e2, e3, e4, e5, e6, Prod.fst, Prod.snd]
  linear_combination (-1 : ℚ) ^ (x0 + 0) * w a1 q1 (x0 + a0 + 1 + 1) * w a2 q2 (x0 + a0 + a1 + 2 + 1) * w a3 q3 (x0 + a0 + a1 + a2 + 3 + 1) * hg

lemma rel5_1 (x0 a0 a1 a2 a3 a4 k : ℕ) (q0 q1 q2 q3 q4 : ℤ)
    (hk : a0 + a1 + a2 + a3 + a4 + 5 = k + k) (Bp : -1 ≤ q0 ∧ q0 ≤ 1) (Br : -1 ≤ q1 ∧ q1 ≤ 1) (Pp : Even ((a0 : ℤ) - q0)) (Pr : Even ((a1 : ℤ) - q1)) :
    coef (a0 + a1 + a2 + a3 + a4 + 5) paperAmp [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] 1 * W (a0 + a1 + a2 + a3 + a4 + 5) [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] =
      coef (a0 + a1 + a2 + a3 + a4 + 5) amp1 [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] 1 * W (a0 + a1 + a2 + a3 + a4 + 5) (merged [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] 1) := by
  have e0 : x0 + a0 + 1 - (x0) - 1 = a0 := by omega
  have e1 : x0 + a0 + a1 + 2 - (x0 + a0 + 1) - 1 = a1 := by omega
  have e2 : x0 + a0 + a1 + a2 + 3 - (x0 + a0 + a1 + 2) - 1 = a2 := by omega
  have e3 : x0 + a0 + a1 + a2 + a3 + 4 - (x0 + a0 + a1 + a2 + 3) - 1 = a3 := by omega
  have e4 : x0 + (a0 + a1 + a2 + a3 + a4 + 5) - (x0 + a0 + a1 + a2 + a3 + 4) - 1 = a4 := by omega
  have e5 : x0 + a0 + a1 + a2 + a3 + a4 + 5 - (x0 + a0 + a1 + a2 + a3 + 4) - 1 = a4 := by omega
  have e6 : x0 + a0 + a1 + 2 - (x0) - 1 = a0 + a1 + 1 := by omega
  have hg := gauge_merge a0 a1 q0 q1 Bp Br Pp Pr (x0 + 1) (x0 + a0 + 1 + 1) ⟨x0 + a0 + 2, by omega⟩
  rw [W_5]
  simp only [merged, prev, List.length_cons, List.length_nil, List.set, List.eraseIdx, coef, pos, chg, csize, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.getElem?_nil, Option.getD_none, Nat.add_one_sub_one, Nat.reduceAdd, Nat.reduceSub, if_true, if_false, Nat.succ_ne_zero, OfNat.ofNat_ne_zero, ite_true, ite_false]
  rw [W_4]
  simp only [e0, e1, e2, e3, e4, e5, e6, Prod.fst, Prod.snd]
  linear_combination (-1 : ℚ) ^ (x0 + a0 + 1 + 1) * w a2 q2 (x0 + a0 + a1 + 2 + 1) * w a3 q3 (x0 + a0 + a1 + a2 + 3 + 1) * w a4 q4 (x0 + a0 + a1 + a2 + a3 + 4 + 1) * hg

lemma rel5_2 (x0 a0 a1 a2 a3 a4 k : ℕ) (q0 q1 q2 q3 q4 : ℤ)
    (hk : a0 + a1 + a2 + a3 + a4 + 5 = k + k) (Bp : -1 ≤ q1 ∧ q1 ≤ 1) (Br : -1 ≤ q2 ∧ q2 ≤ 1) (Pp : Even ((a1 : ℤ) - q1)) (Pr : Even ((a2 : ℤ) - q2)) :
    coef (a0 + a1 + a2 + a3 + a4 + 5) paperAmp [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] 2 * W (a0 + a1 + a2 + a3 + a4 + 5) [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] =
      coef (a0 + a1 + a2 + a3 + a4 + 5) amp1 [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] 2 * W (a0 + a1 + a2 + a3 + a4 + 5) (merged [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] 2) := by
  have e0 : x0 + a0 + 1 - (x0) - 1 = a0 := by omega
  have e1 : x0 + a0 + a1 + 2 - (x0 + a0 + 1) - 1 = a1 := by omega
  have e2 : x0 + a0 + a1 + a2 + 3 - (x0 + a0 + a1 + 2) - 1 = a2 := by omega
  have e3 : x0 + a0 + a1 + a2 + a3 + 4 - (x0 + a0 + a1 + a2 + 3) - 1 = a3 := by omega
  have e4 : x0 + (a0 + a1 + a2 + a3 + a4 + 5) - (x0 + a0 + a1 + a2 + a3 + 4) - 1 = a4 := by omega
  have e5 : x0 + a0 + a1 + a2 + a3 + a4 + 5 - (x0 + a0 + a1 + a2 + a3 + 4) - 1 = a4 := by omega
  have e6 : x0 + a0 + a1 + a2 + 3 - (x0 + a0 + 1) - 1 = a1 + a2 + 1 := by omega
  have hg := gauge_merge a1 a2 q1 q2 Bp Br Pp Pr (x0 + a0 + 1 + 1) (x0 + a0 + a1 + 2 + 1) ⟨x0 + a0 + 1 + a1 + 2, by omega⟩
  rw [W_5]
  simp only [merged, prev, List.length_cons, List.length_nil, List.set, List.eraseIdx, coef, pos, chg, csize, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.getElem?_nil, Option.getD_none, Nat.add_one_sub_one, Nat.reduceAdd, Nat.reduceSub, if_true, if_false, Nat.succ_ne_zero, OfNat.ofNat_ne_zero, ite_true, ite_false]
  rw [W_4]
  simp only [e0, e1, e2, e3, e4, e5, e6, Prod.fst, Prod.snd]
  linear_combination (-1 : ℚ) ^ (x0 + a0 + a1 + 2 + 2) * w a0 q0 (x0 + 1) * w a3 q3 (x0 + a0 + a1 + a2 + 3 + 1) * w a4 q4 (x0 + a0 + a1 + a2 + a3 + 4 + 1) * hg

lemma rel5_3 (x0 a0 a1 a2 a3 a4 k : ℕ) (q0 q1 q2 q3 q4 : ℤ)
    (hk : a0 + a1 + a2 + a3 + a4 + 5 = k + k) (Bp : -1 ≤ q2 ∧ q2 ≤ 1) (Br : -1 ≤ q3 ∧ q3 ≤ 1) (Pp : Even ((a2 : ℤ) - q2)) (Pr : Even ((a3 : ℤ) - q3)) :
    coef (a0 + a1 + a2 + a3 + a4 + 5) paperAmp [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] 3 * W (a0 + a1 + a2 + a3 + a4 + 5) [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] =
      coef (a0 + a1 + a2 + a3 + a4 + 5) amp1 [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] 3 * W (a0 + a1 + a2 + a3 + a4 + 5) (merged [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] 3) := by
  have e0 : x0 + a0 + 1 - (x0) - 1 = a0 := by omega
  have e1 : x0 + a0 + a1 + 2 - (x0 + a0 + 1) - 1 = a1 := by omega
  have e2 : x0 + a0 + a1 + a2 + 3 - (x0 + a0 + a1 + 2) - 1 = a2 := by omega
  have e3 : x0 + a0 + a1 + a2 + a3 + 4 - (x0 + a0 + a1 + a2 + 3) - 1 = a3 := by omega
  have e4 : x0 + (a0 + a1 + a2 + a3 + a4 + 5) - (x0 + a0 + a1 + a2 + a3 + 4) - 1 = a4 := by omega
  have e5 : x0 + a0 + a1 + a2 + a3 + a4 + 5 - (x0 + a0 + a1 + a2 + a3 + 4) - 1 = a4 := by omega
  have e6 : x0 + a0 + a1 + a2 + a3 + 4 - (x0 + a0 + a1 + 2) - 1 = a2 + a3 + 1 := by omega
  have hg := gauge_merge a2 a3 q2 q3 Bp Br Pp Pr (x0 + a0 + a1 + 2 + 1) (x0 + a0 + a1 + a2 + 3 + 1) ⟨x0 + a0 + a1 + 2 + a2 + 2, by omega⟩
  rw [W_5]
  simp only [merged, prev, List.length_cons, List.length_nil, List.set, List.eraseIdx, coef, pos, chg, csize, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.getElem?_nil, Option.getD_none, Nat.add_one_sub_one, Nat.reduceAdd, Nat.reduceSub, if_true, if_false, Nat.succ_ne_zero, OfNat.ofNat_ne_zero, ite_true, ite_false]
  rw [W_4]
  simp only [e0, e1, e2, e3, e4, e5, e6, Prod.fst, Prod.snd]
  linear_combination (-1 : ℚ) ^ (x0 + a0 + a1 + a2 + 3 + 3) * w a0 q0 (x0 + 1) * w a1 q1 (x0 + a0 + 1 + 1) * w a4 q4 (x0 + a0 + a1 + a2 + a3 + 4 + 1) * hg

lemma rel5_4 (x0 a0 a1 a2 a3 a4 k : ℕ) (q0 q1 q2 q3 q4 : ℤ)
    (hk : a0 + a1 + a2 + a3 + a4 + 5 = k + k) (Bp : -1 ≤ q3 ∧ q3 ≤ 1) (Br : -1 ≤ q4 ∧ q4 ≤ 1) (Pp : Even ((a3 : ℤ) - q3)) (Pr : Even ((a4 : ℤ) - q4)) :
    coef (a0 + a1 + a2 + a3 + a4 + 5) paperAmp [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] 4 * W (a0 + a1 + a2 + a3 + a4 + 5) [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] =
      coef (a0 + a1 + a2 + a3 + a4 + 5) amp1 [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] 4 * W (a0 + a1 + a2 + a3 + a4 + 5) (merged [(x0, q0), (x0 + a0 + 1, q1), (x0 + a0 + a1 + 2, q2), (x0 + a0 + a1 + a2 + 3, q3), (x0 + a0 + a1 + a2 + a3 + 4, q4)] 4) := by
  have e0 : x0 + a0 + 1 - (x0) - 1 = a0 := by omega
  have e1 : x0 + a0 + a1 + 2 - (x0 + a0 + 1) - 1 = a1 := by omega
  have e2 : x0 + a0 + a1 + a2 + 3 - (x0 + a0 + a1 + 2) - 1 = a2 := by omega
  have e3 : x0 + a0 + a1 + a2 + a3 + 4 - (x0 + a0 + a1 + a2 + 3) - 1 = a3 := by omega
  have e4 : x0 + (a0 + a1 + a2 + a3 + a4 + 5) - (x0 + a0 + a1 + a2 + a3 + 4) - 1 = a4 := by omega
  have e5 : x0 + a0 + a1 + a2 + a3 + a4 + 5 - (x0 + a0 + a1 + a2 + a3 + 4) - 1 = a4 := by omega
  have e6 : x0 + (a0 + a1 + a2 + a3 + a4 + 5) - (x0 + a0 + a1 + a2 + 3) - 1 = a3 + a4 + 1 := by omega
  have hg := gauge_merge a3 a4 q3 q4 Bp Br Pp Pr (x0 + a0 + a1 + a2 + 3 + 1) (x0 + a0 + a1 + a2 + a3 + 4 + 1) ⟨x0 + a0 + a1 + a2 + 3 + a3 + 2, by omega⟩
  rw [W_5]
  simp only [merged, prev, List.length_cons, List.length_nil, List.set, List.eraseIdx, coef, pos, chg, csize, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.getElem?_nil, Option.getD_none, Nat.add_one_sub_one, Nat.reduceAdd, Nat.reduceSub, if_true, if_false, Nat.succ_ne_zero, OfNat.ofNat_ne_zero, ite_true, ite_false]
  rw [W_4]
  simp only [e0, e1, e2, e3, e4, e5, e6, Prod.fst, Prod.snd]
  linear_combination (-1 : ℚ) ^ (x0 + a0 + a1 + a2 + a3 + 4 + 4) * w a0 q0 (x0 + 1) * w a1 q1 (x0 + a0 + 1 + 1) * w a2 q2 (x0 + a0 + a1 + 2 + 1) * hg

end SS
namespace SS
open Finset
lemma coef_rel_four (L : ℕ) (hL : Even L) (s : St) (hs : valid L s) (hn : s.length = 4)
    (r : ℕ) (hr : r < 4) :
    coef L paperAmp s r * W L s = coef L amp1 s r * W L (merged s r) := by
  obtain ⟨hne, hch, hb, hpar⟩ := hs
  match s, hn, hch, hb, hpar with
  | [(x0, q0), (x1, q1), (x2, q2), (x3, q3)], _, hch, hb, hpar =>
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have b0 := hb (x0, q0) (by simp)
    have p0 := hpar 0 (by simp)
    have b1 := hb (x1, q1) (by simp)
    have p1 := hpar 1 (by simp)
    have b2 := hb (x2, q2) (by simp)
    have p2 := hpar 2 (by simp)
    have b3 := hb (x3, q3) (by simp)
    have p3 := hpar 3 (by simp)
    simp only [csize, pos, chg, List.getD_eq_getElem?_getD] at p0 p1 p2 p3
    norm_num at p0 p1 p2 p3
    simp at b0 b1 b2 b3 hch
    obtain ⟨a0, rfl⟩ : ∃ a0, x1 = x0 + a0 + 1 := ⟨x1 - (x0) - 1, by omega⟩
    obtain ⟨a1, rfl⟩ : ∃ a1, x2 = x0 + a0 + a1 + 2 := ⟨x2 - (x0 + a0 + 1) - 1, by omega⟩
    obtain ⟨a2, rfl⟩ : ∃ a2, x3 = x0 + a0 + a1 + a2 + 3 := ⟨x3 - (x0 + a0 + a1 + 2) - 1, by omega⟩
    obtain ⟨a3, rfl⟩ : ∃ a3, L = a0 + a1 + a2 + a3 + 4 := ⟨L - (x0 + a0 + a1 + a2 + 3) + x0 - 1, by omega⟩
    have P0 : Even ((a0 : ℤ) - q0) := by
      have e : x0 + a0 + 1 - (x0) - 1 = a0 := by omega
      rw [e] at p0; exact p0
    have B0 : -1 ≤ q0 ∧ q0 ≤ 1 := ⟨b0.2.1, b0.2.2⟩
    have P1 : Even ((a1 : ℤ) - q1) := by
      have e : x0 + a0 + a1 + 2 - (x0 + a0 + 1) - 1 = a1 := by omega
      rw [e] at p1; exact p1
    have B1 : -1 ≤ q1 ∧ q1 ≤ 1 := ⟨b1.2.1, b1.2.2⟩
    have P2 : Even ((a2 : ℤ) - q2) := by
      have e : x0 + a0 + a1 + a2 + 3 - (x0 + a0 + a1 + 2) - 1 = a2 := by omega
      rw [e] at p2; exact p2
    have B2 : -1 ≤ q2 ∧ q2 ≤ 1 := ⟨b2.2.1, b2.2.2⟩
    have P3 : Even ((a3 : ℤ) - q3) := by
      have e : x0 + (a0 + a1 + a2 + a3 + 4) - (x0 + a0 + a1 + a2 + 3) - 1 = a3 := by omega
      rw [e] at p3; exact p3
    have B3 : -1 ≤ q3 ∧ q3 ≤ 1 := ⟨b3.2.1, b3.2.2⟩
    obtain ⟨k, hk⟩ := hL
    interval_cases r
    · exact rel4_0 x0 a0 a1 a2 a3 k q0 q1 q2 q3 hk B3 B0 P3 P0
    · exact rel4_1 x0 a0 a1 a2 a3 k q0 q1 q2 q3 hk B0 B1 P0 P1
    · exact rel4_2 x0 a0 a1 a2 a3 k q0 q1 q2 q3 hk B1 B2 P1 P2
    · exact rel4_3 x0 a0 a1 a2 a3 k q0 q1 q2 q3 hk B2 B3 P2 P3

lemma coef_rel_five (L : ℕ) (hL : Even L) (s : St) (hs : valid L s) (hn : s.length = 5)
    (r : ℕ) (hr : r < 5) :
    coef L paperAmp s r * W L s = coef L amp1 s r * W L (merged s r) := by
  obtain ⟨hne, hch, hb, hpar⟩ := hs
  match s, hn, hch, hb, hpar with
  | [(x0, q0), (x1, q1), (x2, q2), (x3, q3), (x4, q4)], _, hch, hb, hpar =>
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have b0 := hb (x0, q0) (by simp)
    have p0 := hpar 0 (by simp)
    have b1 := hb (x1, q1) (by simp)
    have p1 := hpar 1 (by simp)
    have b2 := hb (x2, q2) (by simp)
    have p2 := hpar 2 (by simp)
    have b3 := hb (x3, q3) (by simp)
    have p3 := hpar 3 (by simp)
    have b4 := hb (x4, q4) (by simp)
    have p4 := hpar 4 (by simp)
    simp only [csize, pos, chg, List.getD_eq_getElem?_getD] at p0 p1 p2 p3 p4
    norm_num at p0 p1 p2 p3 p4
    simp at b0 b1 b2 b3 b4 hch
    obtain ⟨a0, rfl⟩ : ∃ a0, x1 = x0 + a0 + 1 := ⟨x1 - (x0) - 1, by omega⟩
    obtain ⟨a1, rfl⟩ : ∃ a1, x2 = x0 + a0 + a1 + 2 := ⟨x2 - (x0 + a0 + 1) - 1, by omega⟩
    obtain ⟨a2, rfl⟩ : ∃ a2, x3 = x0 + a0 + a1 + a2 + 3 := ⟨x3 - (x0 + a0 + a1 + 2) - 1, by omega⟩
    obtain ⟨a3, rfl⟩ : ∃ a3, x4 = x0 + a0 + a1 + a2 + a3 + 4 := ⟨x4 - (x0 + a0 + a1 + a2 + 3) - 1, by omega⟩
    obtain ⟨a4, rfl⟩ : ∃ a4, L = a0 + a1 + a2 + a3 + a4 + 5 := ⟨L - (x0 + a0 + a1 + a2 + a3 + 4) + x0 - 1, by omega⟩
    have P0 : Even ((a0 : ℤ) - q0) := by
      have e : x0 + a0 + 1 - (x0) - 1 = a0 := by omega
      rw [e] at p0; exact p0
    have B0 : -1 ≤ q0 ∧ q0 ≤ 1 := ⟨b0.2.1, b0.2.2⟩
    have P1 : Even ((a1 : ℤ) - q1) := by
      have e : x0 + a0 + a1 + 2 - (x0 + a0 + 1) - 1 = a1 := by omega
      rw [e] at p1; exact p1
    have B1 : -1 ≤ q1 ∧ q1 ≤ 1 := ⟨b1.2.1, b1.2.2⟩
    have P2 : Even ((a2 : ℤ) - q2) := by
      have e : x0 + a0 + a1 + a2 + 3 - (x0 + a0 + a1 + 2) - 1 = a2 := by omega
      rw [e] at p2; exact p2
    have B2 : -1 ≤ q2 ∧ q2 ≤ 1 := ⟨b2.2.1, b2.2.2⟩
    have P3 : Even ((a3 : ℤ) - q3) := by
      have e : x0 + a0 + a1 + a2 + a3 + 4 - (x0 + a0 + a1 + a2 + 3) - 1 = a3 := by omega
      rw [e] at p3; exact p3
    have B3 : -1 ≤ q3 ∧ q3 ≤ 1 := ⟨b3.2.1, b3.2.2⟩
    have P4 : Even ((a4 : ℤ) - q4) := by
      have e : x0 + (a0 + a1 + a2 + a3 + a4 + 5) - (x0 + a0 + a1 + a2 + a3 + 4) - 1 = a4 := by omega
      rw [e] at p4; exact p4
    have B4 : -1 ≤ q4 ∧ q4 ≤ 1 := ⟨b4.2.1, b4.2.2⟩
    obtain ⟨k, hk⟩ := hL
    interval_cases r
    · exact rel5_0 x0 a0 a1 a2 a3 a4 k q0 q1 q2 q3 q4 hk B4 B0 P4 P0
    · exact rel5_1 x0 a0 a1 a2 a3 a4 k q0 q1 q2 q3 q4 hk B0 B1 P0 P1
    · exact rel5_2 x0 a0 a1 a2 a3 a4 k q0 q1 q2 q3 q4 hk B1 B2 P1 P2
    · exact rel5_3 x0 a0 a1 a2 a3 a4 k q0 q1 q2 q3 q4 hk B2 B3 P2 P3
    · exact rel5_4 x0 a0 a1 a2 a3 a4 k q0 q1 q2 q3 q4 hk B3 B4 P3 P4

end SS
namespace SS
open Finset

lemma qvec_gauge' (L : ℕ) (s : St) (h2 : 2 ≤ s.length)
    (hrel : ∀ r < s.length, coef L paperAmp s r * W L s = coef L amp1 s r * W L (merged s r)) :
    W L s • qvec L paperAmp s = G L (qvec L amp1 s) := by
  have h2' : ¬ s.length < 2 := by omega
  simp only [qvec, h2', if_false, map_sum, Finset.smul_sum, map_smul, G_single, smul_smul]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  rw [mul_comm (W L s), hrel r (Finset.mem_range.mp hr), one_mul]

lemma Q_G_four (L : ℕ) (hL : Even L) (x : St →₀ ℚ)
    (hx : ∀ t ∈ x.support, valid L t ∧ t.length = 4) :
    Q L paperAmp (G L x) = G L (Q L amp1 x) := by
  conv_lhs => rw [← x.sum_single]
  conv_rhs => rw [← x.sum_single]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have hg := qvec_gauge' L t (by rw [(hx t ht).2]; omega)
    (fun r hr => coef_rel_four L hL t (hx t ht).1 (hx t ht).2 r (by rw [(hx t ht).2] at hr; exact hr))
  rw [G_single, map_smul, Q_single, one_smul, Q_single, map_smul, ← hg, smul_smul]

lemma PhiG4_Q_single (L : ℕ) (hL : Even L) (s : St) (hs : valid L s) :
    Phi4 (Ginv L (qvec L paperAmp s)) = 0 := by
  by_cases h5 : s.length = 5
  · have hg := qvec_gauge' L s (by omega)
      (fun r hr => coef_rel_five L hL s hs h5 r (by omega))
    have hW := W_ne_zero L s
    have : qvec L paperAmp s = (W L s)⁻¹ • G L (qvec L amp1 s) := by
      rw [← hg, smul_smul, inv_mul_cancel₀ hW, one_smul]
    rw [this, map_smul, Ginv_G, map_smul, Phi4_Q_single L s hs, smul_zero]
  · by_cases h2 : s.length < 2
    · simp [qvec, h2]
    · simp only [qvec, h2, if_false, map_sum, map_smul, Ginv, Phi4,
        Finsupp.linearCombination_single, smul_eq_mul]
      refine Finset.sum_eq_zero (fun r hr => ?_)
      have hl := merged_length s r (Finset.mem_range.mp hr)
      rw [phi4_eq_zero_of_len _ (by omega)]
      simp

lemma PhiG4_Q_supported (L : ℕ) (hL : Even L) (x : St →₀ ℚ) (hx : ∀ t ∈ x.support, valid L t) :
    Phi4 (Ginv L (Q L paperAmp x)) = 0 := by
  conv_lhs => rw [← x.sum_single]
  simp only [Finsupp.sum, map_sum, Q_single, map_smul, smul_eq_mul]
  exact Finset.sum_eq_zero (fun t ht => by rw [PhiG4_Q_single L hL t (hx t ht), mul_zero])

/-- **Four-hole family, the paper's amplitudes.** For every even `L ≥ 6`, `G psi4` is a
nonzero combination of valid four-hole states, closed under the paper's `Q̄↑` and not
`Q̄↑` of any combination of valid states. -/
theorem main_paper4 (L : ℕ) (hL : Even L) (h6 : 6 ≤ L) :
    (∀ t ∈ (G L (psi4 L)).support, valid L t ∧ t.length = 4) ∧ G L (psi4 L) ≠ 0 ∧
      Q L paperAmp (G L (psi4 L)) = 0 ∧
      ∀ x : St →₀ ℚ, (∀ t ∈ x.support, valid L t) → Q L paperAmp x ≠ G L (psi4 L) := by
  have hP : Phi4 (psi4 L) ≠ 0 := by
    rw [Phi4_psi4 L hL h6]
    have : (6 : ℚ) ≤ L := by exact_mod_cast h6
    intro h; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hsub : (G L (psi4 L)).support ⊆ (psi4 L).support := by
      intro u hu
      rw [Finsupp.mem_support_iff, G_apply] at hu
      rw [Finsupp.mem_support_iff]
      intro h0; apply hu; rw [h0, zero_mul]
    exact psi4_support L hL h6 t (hsub ht)
  · intro h; apply hP; rw [← Ginv_G L (psi4 L), h, map_zero, map_zero]
  · rw [Q_G_four L hL _ (psi4_support L hL h6), Q_psi4 L hL h6, map_zero]
  · intro x hx he; apply hP
    rw [← Ginv_G L (psi4 L), ← he, PhiG4_Q_supported L hL x hx]

end SS
