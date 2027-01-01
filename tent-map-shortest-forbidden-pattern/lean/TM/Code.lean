import TM.LemmaW
import TM.LemmaC

/-! Binary coding of words by points of the full tent map. -/

open Finset

namespace TM

/-- prefix parity: `bb u k` = parity of the number of `R`s in `u 0 … u k` -/
def bb (u : Wd) : ℕ → Bool
  | 0 => u 0
  | k + 1 => xor (bb u k) (u (k + 1))

lemma par_succ (u : Wd) (d : ℕ) : par u (d + 1) = xor (par u d) (u d) := by
  unfold par
  rw [Finset.range_add_one, Finset.filter_insert]
  set c := #({i ∈ range d | u i = true}) with hc
  cases h : u d
  · simp only [Bool.false_eq_true, if_false, Bool.xor_false]
    rfl
  · simp only [if_true]
    rw [Finset.card_insert_of_notMem (by simp), ← hc]
    by_cases h2 : c % 2 = 1
    · have : ¬ (c + 1) % 2 = 1 := by omega
      simp [h2, this]
    · have : (c + 1) % 2 = 1 := by omega
      simp [h2, this]

lemma par_bb (u : Wd) (k : ℕ) : par u (k + 1) = bb u k := by
  induction k with
  | zero => rw [par_succ]; simp [par, bb]
  | succ k ih => rw [par_succ, ih]; rfl

lemma bb_sh (u : Wd) (k : ℕ) : bb u (k + 1) = xor (u 0) (bb (sh u 1) k) := by
  induction k with
  | zero => simp [bb, sh]
  | succ k ih => simp only [bb] at *; rw [ih]; simp [sh]

noncomputable def cf (c : ℕ → Bool) (k : ℕ) : ℝ := if c k then (1 / 2 : ℝ) ^ (k + 1) else 0

lemma cf_nonneg (c : ℕ → Bool) (k : ℕ) : 0 ≤ cf c k := by unfold cf; split_ifs <;> positivity
lemma cf_le (c : ℕ → Bool) (k : ℕ) : cf c k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  unfold cf
  split_ifs with h
  · exact le_rfl
  · positivity

lemma geo_summable : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
  simpa [pow_succ] using (summable_geometric_two).mul_right (1 / 2 : ℝ)

lemma geo_sum : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
  rw [show (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) = fun k => (1 / 2) * (1 / 2) ^ k by
    funext k; ring, tsum_mul_left, tsum_geometric_two]; norm_num

lemma cf_summable (c : ℕ → Bool) : Summable (cf c) :=
  Summable.of_nonneg_of_le (cf_nonneg c) (cf_le c) geo_summable

noncomputable def P (u : Wd) : ℝ := ∑' k, cf (bb u) k

lemma P_nonneg (u : Wd) : 0 ≤ P u := tsum_nonneg (cf_nonneg _)
lemma P_le_one (u : Wd) : P u ≤ 1 := by
  rw [← geo_sum]; exact Summable.tsum_le_tsum (cf_le _) (cf_summable _) geo_summable

lemma cf_compl (c : ℕ → Bool) (k : ℕ) : cf (fun k => !c k) k = (1 / 2 : ℝ) ^ (k + 1) - cf c k := by
  unfold cf; cases h : c k <;> simp [h]

lemma P_shift (u : Wd) : T (P u) = P (sh u 1) := by
  unfold P
  rw [(cf_summable (bb u)).tsum_eq_zero_add]
  cases h0 : u 0
  · have e : ∀ k, cf (bb u) (k + 1) = (1 / 2) * cf (bb (sh u 1)) k := by
      intro k; unfold cf; rw [bb_sh, h0]; simp only [Bool.false_xor]; split_ifs <;> ring
    have hz : cf (bb u) 0 = 0 := by simp [cf, bb, h0]
    simp only [e, hz, zero_add, tsum_mul_left]
    have := P_le_one (sh u 1)
    unfold P at this
    rw [T_left (by nlinarith)]; ring
  · have e : ∀ k, cf (bb u) (k + 1) = (1 / 2) * ((1 / 2 : ℝ) ^ (k + 1) - cf (bb (sh u 1)) k) := by
      intro k
      rw [← cf_compl]
      unfold cf; rw [bb_sh, h0]; simp only [Bool.true_xor]; split_ifs <;> ring
    have hz : cf (bb u) 0 = 1 / 2 := by simp [cf, bb, h0]
    simp only [e, hz, tsum_mul_left]
    rw [Summable.tsum_sub geo_summable (cf_summable _), geo_sum]
    have h1 := P_le_one (sh u 1)
    have h2 := P_nonneg (sh u 1)
    unfold P at h1 h2
    rw [T_right (by nlinarith)]; ring

lemma P_iter (u : Wd) (k : ℕ) : T^[k] (P u) = P (sh u k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, P_shift]
    congr 1
    funext n
    simp only [sh]
    congr 1
    omega

lemma InfR_sh {u : Wd} (h : InfR u) (j : ℕ) : InfR (sh u j) := by
  intro N
  obtain ⟨k, hk, hu⟩ := h (N + j)
  exact ⟨k - j, by omega, by simp [sh, show k - j + j = k by omega, hu]⟩

lemma P_lt {u v : Wd} (h : TLt u v) (hu : InfR u) : P u < P v := by
  obtain ⟨d, ha, hb, hc⟩ := h
  have agree : ∀ k < d, bb u k = bb v k := by
    intro k hk
    rw [← par_bb, ← par_bb]
    exact par_congr (fun i hi => ha i (by omega))
  have hud : bb u d = false := by
    rw [← par_bb, par_succ]; rw [← hc]; simp
  have hvd : bb v d = true := by
    rw [← par_bb, par_succ, ← par_congr ha]
    cases h1 : u d <;> cases h2 : v d <;> simp_all
  -- some k > d with bb u k = false
  have hex : ∃ k, d < k ∧ bb u k = false := by
    obtain ⟨k, hk, hk'⟩ := hu (d + 2)
    by_contra hne
    push Not at hne
    have h1 := hne k (by omega)
    have h2 := hne (k - 1) (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have : bb u (j + 1) = xor (bb u j) (u (j + 1)) := rfl
    simp only [Nat.add_sub_cancel] at h2
    simp_all
  obtain ⟨k0, hk0, hk0'⟩ := hex
  unfold P
  rw [← (cf_summable (bb u)).sum_add_tsum_nat_add (d + 1),
    ← (cf_summable (bb v)).sum_add_tsum_nat_add (d + 1)]
  have hsum : ∑ i ∈ range (d + 1), cf (bb u) i + (1 / 2 : ℝ) ^ (d + 1) =
      ∑ i ∈ range (d + 1), cf (bb v) i := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hh : ∀ i ∈ range d, cf (bb u) i = cf (bb v) i := fun i hi => by
      unfold cf; rw [agree i (by simpa using hi)]
    rw [Finset.sum_congr rfl hh]
    have e1 : cf (bb u) d = 0 := by simp [cf, hud]
    have e2 : cf (bb v) d = (1 / 2) ^ (d + 1) := by simp [cf, hvd]
    rw [e1, e2]; ring
  have htail : ∑' i, cf (bb u) (i + (d + 1)) < (1 / 2 : ℝ) ^ (d + 1) := by
    have hgeo : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (d + 1) + 1) = (1 / 2) ^ (d + 1) := by
      rw [show (fun i : ℕ => (1 / 2 : ℝ) ^ (i + (d + 1) + 1)) =
          fun i => (1 / 2) ^ (d + 1) * (1 / 2) ^ (i + 1) by funext i; ring, tsum_mul_left, geo_sum,
        mul_one]
    rw [← hgeo]
    apply Summable.tsum_lt_tsum (i := k0 - (d + 1)) (fun i => cf_le _ _)
    · rw [show k0 - (d + 1) + (d + 1) = k0 by omega]; simp [cf, hk0']
    · exact (cf_summable _).comp_injective (add_left_injective _)
    · exact (geo_summable.comp_injective (add_left_injective (d + 1)))
  have hvt : 0 ≤ ∑' i, cf (bb v) (i + (d + 1)) := tsum_nonneg (fun _ => cf_nonneg _ _)
  linarith

end TM
