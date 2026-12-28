import KunzerWirsing.Digits2
import KunzerWirsing.Counterexample
open Polynomial

namespace KW

variable (K : Type) [Field K] (p ρ : ℕ) [hp : Fact p.Prime] [CharP K p]

/-! ### `binom(q-1, k) ≢ 0 (mod p)` -/

lemma choose_qm1_ne_zero (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) (k : ℕ) (hk : k ≤ p ^ ρ - 1) :
    (((p ^ ρ - 1).choose k : ℕ) : K) ≠ 0 := by
  have hq := q_ge p ρ hρ
  set n := p ^ ρ - 1 with hn
  have hqn : p ^ ρ = n + 1 := by omega
  have hodd : Odd (p ^ ρ) := (hp.out.odd_of_ne_two hp2).pow
  -- (X - 1)^(n+1) = X^(n+1) - 1 = (∑ X^k) (X - 1)
  have h1 : ((X : K[X]) + C (-1)) ^ (n + 1) = X ^ (n + 1) + C (-1) := by
    rw [← hqn, add_pow_char_pow (X : K[X]) (C (-1)) p ρ, ← C_pow, hodd.neg_one_pow]
  have h2 : (∑ k ∈ Finset.range (n + 1), (X : K[X]) ^ k) * (X + C (-1)) = X ^ (n + 1) + C (-1) := by
    rw [show (X : K[X]) + C (-1) = X - 1 by simp [sub_eq_add_neg], geom_sum_mul]
    simp [sub_eq_add_neg]
  have hne : ((X : K[X]) + C (-1)) ≠ 0 := X_add_C_ne_zero _
  have h3 : ((X : K[X]) + C (-1)) ^ n = ∑ k ∈ Finset.range (n + 1), (X : K[X]) ^ k := by
    apply mul_right_cancel₀ hne
    rw [← pow_succ, h1, h2]
  have h4 := congrArg (fun f => f.coeff k) h3
  simp only [coeff_X_add_C_pow, finsetSum_coeff, coeff_X_pow] at h4
  rw [Finset.sum_eq_single k (fun b _ hb => if_neg (Ne.symm hb)) (fun h => by simp at h; omega),
    if_pos rfl] at h4
  intro h0; rw [h0, mul_zero] at h4; exact zero_ne_one h4

/-! ### Carlitz coefficients: lowest term `Y^(i-k)` -/

def TD (x : R K) (d : ℕ) : Prop := x.coeff d = 1 ∧ ∀ m < d, x.coeff m = 0

lemma c_TD (hρ : 1 ≤ ρ) (i : ℕ) : ∀ k ≤ i, TD K (c K p ρ i k) (i - k) := by
  have hq := q_ge p ρ hρ
  induction i with
  | zero => intro k hk; obtain rfl : k = 0 := by omega
            simp [TD, c]
  | succ i ih =>
    intro k hk
    have hc : c K p ρ (i + 1) k = (if k = 0 then 0 else c K p ρ i (k - 1)) + (X : R K) ^ (p ^ ρ) ^ k * c K p ρ i k := rfl
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [hc]; simp only [↓reduceIte, zero_add, pow_zero, pow_one]
      obtain ⟨h1, h2⟩ := ih 0 (by omega)
      refine ⟨?_, ?_⟩
      · rw [show i + 1 - 0 = i + 1 by omega, coeff_X_mul]; simpa using h1
      · intro m hm
        rcases m with _ | m
        · simp
        · rw [coeff_X_mul]; exact h2 m (by omega)
    · rw [hc, if_neg (by omega)]
      obtain ⟨h1, h2⟩ := ih (k - 1) (by omega)
      have hy : ∀ m ≤ i + 1 - k, ((X : R K) ^ (p ^ ρ) ^ k * c K p ρ i k).coeff m = 0 := by
        intro m hm
        rw [coeff_X_pow_mul']
        split_ifs with hle
        · have hqk : 2 ≤ (p ^ ρ) ^ k := le_trans hq (Nat.le_self_pow (by omega) _)
          by_cases hki : k ≤ i
          · exact (ih k hki).2 _ (by omega)
          · rw [c_eq_zero K p ρ i k (by omega), coeff_zero]
        · rfl
      refine ⟨?_, ?_⟩
      · rw [coeff_add, hy _ le_rfl, add_zero, show i + 1 - k = i - (k - 1) by omega]; exact h1
      · intro m hm
        rw [coeff_add, hy m (by omega), add_zero]; exact h2 m (by omega)

lemma TD_ne_zero {x : R K} {d : ℕ} (h : TD K x d) : x ≠ 0 := by
  intro h0; have := h.1; rw [h0, coeff_zero] at this; exact zero_ne_one this

lemma TD_natTrailingDegree {x : R K} {d : ℕ} (h : TD K x d) : x.natTrailingDegree = d :=
  le_antisymm (natTrailingDegree_le_of_ne_zero (by rw [h.1]; exact one_ne_zero))
    (le_natTrailingDegree (TD_ne_zero K h) h.2)

lemma neg_one_pow_R (m : ℕ) : ((-1 : R K) ^ m) = C ((-1 : K) ^ m) := by simp

lemma a_ne_zero (hρ : 1 ≤ ρ) (i k : ℕ) (hk : k ≤ i) : a K p ρ i k ≠ 0 := by
  rw [a, neg_one_pow_R]
  exact mul_ne_zero (by simp) (TD_ne_zero K (c_TD K p ρ hρ i k hk))

lemma a_natTrailingDegree (hρ : 1 ≤ ρ) (i k : ℕ) (hk : k ≤ i) :
    (a K p ρ i k).natTrailingDegree = i - k := by
  rw [a, neg_one_pow_R, natTrailingDegree_mul (by simp) (TD_ne_zero K (c_TD K p ρ hρ i k hk)),
    natTrailingDegree_C, zero_add, TD_natTrailingDegree K (c_TD K p ρ hρ i k hk)]

lemma natTrailingDegree_pow' (x : R K) (hx : x ≠ 0) (m : ℕ) :
    (x ^ m).natTrailingDegree = m * x.natTrailingDegree := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, natTrailingDegree_mul (pow_ne_zero _ hx) hx, ih]; ring

/-! ### Zero criterion and valuation for `F` -/

lemma F_spec (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) (i : ℕ) (d : ℕ → ℕ) :
    ∀ r, r ≤ i → ∀ M, M ≤ p ^ ρ - 1 →
      (F K (a K p ρ i) r M d ≠ 0 ↔
        ∀ s < r, (((if s + 1 = r then M else d (s + 1)).choose (d s) : ℕ) : K) ≠ 0) ∧
      (F K (a K p ρ i) r M d ≠ 0 →
        (F K (a K p ρ i) r M d).natTrailingDegree = (i - r) * M + ∑ s ∈ Finset.range r, d s) := by
  intro r
  induction r with
  | zero =>
    intro _ M _
    simp only [F, Finset.range_zero, Finset.sum_empty, add_zero]
    have hb := a_ne_zero K p ρ hρ i 0 (by omega)
    refine ⟨⟨fun _ s hs => by omega, fun _ => pow_ne_zero _ hb⟩, fun _ => ?_⟩
    rw [natTrailingDegree_pow' K _ hb, a_natTrailingDegree K p ρ hρ i 0 (by omega)]; ring
  | succ r ih =>
    intro hr M hM
    have hb := a_ne_zero K p ρ hρ i (r + 1) hr
    simp only [F]
    have hcast : ∀ x y : ℕ, (((x.choose y : ℕ) : R K) = 0 ↔ ((x.choose y : ℕ) : K) = 0) := by
      intro x y; rw [← map_natCast (C : K →+* R K), C_eq_zero]
    by_cases hdM : d r ≤ M
    · have ih' := ih (by omega) (d r) (by omega)
      constructor
      · constructor
        · intro hne s hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | rfl
          · have hF : F K (a K p ρ i) r (d r) d ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hne; exact hne rfl
            have := ih'.1.1 hF s hs'
            rw [if_neg (by omega)]
            by_cases hsr : s + 1 = r
            · rw [if_pos hsr] at this; rw [hsr]; exact this
            · rw [if_neg hsr] at this; exact this
          · rw [if_pos rfl]
            intro h0; apply hne; rw [(hcast _ _).mpr h0]; simp
        · intro hall
          refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hb)) ?_
          · intro h0; exact hall r (by omega) (by rw [if_pos rfl]; exact (hcast _ _).mp h0)
          · apply ih'.1.2
            intro s hs
            have := hall s (by omega)
            rw [if_neg (by omega)] at this
            by_cases hsr : s + 1 = r
            · rw [if_pos hsr, ← hsr]; exact this
            · rw [if_neg hsr]; exact this
      · intro hne
        have hF : F K (a K p ρ i) r (d r) d ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hne; exact hne rfl
        have hch : ((M.choose (d r) : ℕ) : R K) ≠ 0 := by
          intro h0; rw [h0] at hne; simp at hne
        rw [natTrailingDegree_mul (mul_ne_zero hch (pow_ne_zero _ hb)) hF,
          natTrailingDegree_mul hch (pow_ne_zero _ hb), natTrailingDegree_natCast,
          natTrailingDegree_pow' K _ hb, a_natTrailingDegree K p ρ hρ i (r + 1) hr,
          ih'.2 hF, Finset.sum_range_succ]
        have e1 : (i - r) * d r = (i - (r + 1)) * d r + d r := by
          rw [show i - r = (i - (r + 1)) + 1 by omega]; ring
        have e2 : (i - (r + 1)) * M = (i - (r + 1)) * (M - d r) + (i - (r + 1)) * d r := by
          rw [← mul_add, Nat.sub_add_cancel hdM]
        rw [e1, e2]; ring
    · push_neg at hdM
      rw [Nat.choose_eq_zero_of_lt hdM]
      simp only [Nat.cast_zero, zero_mul, ne_eq, not_true_eq_false, false_iff, IsEmpty.forall_iff,
        and_true]
      push_neg
      exact ⟨r, by omega, by rw [if_pos rfl, Nat.choose_eq_zero_of_lt hdM, Nat.cast_zero]⟩

/-! ### Main theorem: the corrected Conjecture 6.11 -/

lemma qm1_dsum (hρ : 1 ≤ ρ) (i : ℕ) : (p ^ ρ) ^ i - 1 = dsum (p ^ ρ) (fun _ => p ^ ρ - 1) i := by
  have := e_spec p ρ hρ i
  rw [e_eq_dsum] at this
  have h2 : dsum (p ^ ρ) (fun _ => p ^ ρ - 1) i = (p ^ ρ - 1) * dsum (p ^ ρ) (fun _ => 1) i := by
    simp only [dsum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun s _ => by ring)
  omega

theorem coeff_h_digits (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) (i j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ (p ^ ρ) ^ i) :
    (h K p ρ i).coeff j =
      F K (a K p ρ i) i (p ^ ρ - 1) (fun s => ((p ^ ρ) ^ i - j) / (p ^ ρ) ^ s % p ^ ρ) := by
  have hq := q_ge p ρ hρ
  set d : ℕ → ℕ := fun s => ((p ^ ρ) ^ i - j) / (p ^ ρ) ^ s % p ^ ρ with hd
  have hdlt : ∀ s, d s ≤ p ^ ρ - 1 := fun s => by
    have := Nat.mod_lt (((p ^ ρ) ^ i - j) / (p ^ ρ) ^ s) (show 0 < p ^ ρ by omega); simp only [hd]; omega
  have hN : (p ^ ρ) ^ i - j = dsum (p ^ ρ) d i := digits_expand (p ^ ρ) (by omega) i _ (by omega)
  have hE : j - 1 = dsum (p ^ ρ) (fun s => (p ^ ρ - 1) - d s) i := by
    have h1 := qm1_dsum p ρ hρ i
    have h2 : dsum (p ^ ρ) (fun s => (p ^ ρ - 1) - d s) i + dsum (p ^ ρ) d i
        = dsum (p ^ ρ) (fun _ => p ^ ρ - 1) i := by
      simp only [dsum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← add_mul, Nat.sub_add_cancel (hdlt s)]
    omega
  have hj' : j = (j - 1) + 1 := by omega
  conv_lhs => rw [hj']
  rw [h_closed K p ρ hp2 hρ, coeff_X_mul, S, hE]
  exact coeff_P_pow_digits K p ρ hρ (a K p ρ i) i (p ^ ρ - 1) d le_rfl (fun s _ => hdlt s)

end KW
