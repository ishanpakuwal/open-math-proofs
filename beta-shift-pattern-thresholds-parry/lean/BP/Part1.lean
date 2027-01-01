import BP.Cases

/-!
# Lemma 1: words of value 1 with tails at most 1

`tval β f j = Σ_k f (j+k) β^{-(k+1)}` is the value of the tail of `f` from position `j`.
If `f` is eventually periodic, has value 1 and all its tails have value `≤ 1`, then the orbit
of 1 is finite.
-/

namespace BP
open Finset

noncomputable def tval (β : ℝ) (f : ℕ → ℕ) (j : ℕ) : ℝ := ∑' k, (f (j + k) : ℝ) / β ^ (k + 1)

section
variable {β : ℝ} (hβ : 1 < β) {f : ℕ → ℕ} {M : ℕ} (hM : ∀ k, f k ≤ M)
include hβ hM

lemma tval_summable (j : ℕ) : Summable (fun k => (f (j + k) : ℝ) / β ^ (k + 1)) := by
  have hβ0 : 0 < β := by linarith
  have hg : Summable (fun k : ℕ => (M : ℝ) / β * (1 / β) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hβ0).2 hβ)).mul_left _
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hg
  rw [show (M : ℝ) / β * (1 / β) ^ k = M / β ^ (k + 1) by
    rw [one_div_pow, pow_succ]; field_simp]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hM _) (by positivity)

lemma tval_rec (j : ℕ) : tval β f j = ((f j : ℝ) + tval β f (j + 1)) / β := by
  have hβ0 : 0 < β := by linarith
  unfold tval
  rw [(tval_summable hβ hM j).tsum_eq_zero_add]
  have : ∀ k, (f (j + (k + 1)) : ℝ) / β ^ (k + 1 + 1) = ((f (j + 1 + k) : ℝ) / β ^ (k + 1)) / β := by
    intro k; rw [show j + (k + 1) = j + 1 + k by omega, pow_succ]; field_simp
  simp only [this, add_zero, pow_one]
  rw [tsum_div_const]; ring

end

lemma tval_nonneg {β : ℝ} (hβ : 1 < β) (f : ℕ → ℕ) (j : ℕ) : 0 ≤ tval β f j :=
  tsum_nonneg (fun k => by
    have : (0 : ℝ) < β := by linarith
    positivity)

/-- **Lemma 1.** An eventually periodic word of value 1 whose tails all have value `≤ 1`
makes `β` a Parry number. -/
theorem parry_of_word {β : ℝ} (hβ : 1 < β) (f : ℕ → ℕ) (M a q : ℕ) (hM : ∀ k, f k ≤ M)
    (hq : 0 < q) (hper : ∀ k, a ≤ k → f (k + q) = f k)
    (h1 : tval β f 0 = 1) (hle : ∀ j, tval β f j ≤ 1) : IsParry β := by
  classical
  have hβ0 : 0 < β := by linarith
  refine ⟨hβ, ?_⟩
  -- tail values are eventually periodic, so they take finitely many values
  have tper : ∀ j, a ≤ j → tval β f (j + q) = tval β f j := by
    intro j hj; unfold tval
    congr 1; ext k; rw [show j + q + k = (j + k) + q by omega, hper _ (by omega)]
  have tfin : (Set.range (tval β f)).Finite := by
    apply (Set.finite_range (fun i : Fin (a + q) => tval β f i)).subset
    rintro _ ⟨j, rfl⟩
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < a + q
      · exact ⟨⟨j, hj⟩, rfl⟩
      · have := ih (j - q) (by omega)
        rw [← tper (j - q) (by omega), show j - q + q = j by omega] at this
        exact this
  -- following the orbit of 1 along f
  have follow : ∀ d, (∀ k, 1 ≤ k → k < d → tval β f k < 1) →
      ∀ k, k < d → orb β 1 k = tval β f k := by
    intro d hd k
    induction k with
    | zero => intro _; rw [orb_zero, h1]
    | succ k ih =>
      intro hk
      rw [orb_succ, ih (by omega)]
      unfold gT
      rw [tval_rec hβ hM k, show β * (((f k : ℝ) + tval β f (k + 1)) / β) =
        (f k : ℝ) + tval β f (k + 1) by field_simp, Int.fract_natCast_add, Int.fract_eq_self]
      exact ⟨tval_nonneg hβ f _, hd (k + 1) (by omega) hk⟩
  by_cases hJ : ∃ d, 1 ≤ d ∧ tval β f d = 1
  · set d := Nat.find hJ with hd
    have hd1 : 1 ≤ d := (Nat.find_spec hJ).1
    have hdv : tval β f d = 1 := (Nat.find_spec hJ).2
    have below : ∀ k, 1 ≤ k → k < d → tval β f k < 1 := by
      intro k hk hkd
      rcases lt_or_eq_of_le (hle k) with h | h
      · exact h
      · exact absurd ⟨hk, h⟩ (Nat.find_min hJ hkd)
    have hzero : orb β 1 d = 0 := by
      obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [hd', orb_succ, follow d below d' (by omega)]
      unfold gT
      rw [tval_rec hβ hM d', ← hd', hdv, show β * (((f d' : ℝ) + 1) / β) = (f d' : ℝ) + 1 by
        field_simp]
      rw [show ((f d' : ℝ) + 1) = ((f d' + 1 : ℕ) : ℝ) by push_cast; ring, Int.fract_natCast]
    apply (Set.finite_range (fun i : Fin (d + 1) => orb β 1 i)).subset
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ d
    · exact ⟨⟨k, by omega⟩, rfl⟩
    · refine ⟨⟨d, by omega⟩, ?_⟩
      show orb β 1 d = orb β 1 k
      rw [show k = d + (k - d) by omega, orb_add, hzero, orb_of_zero]
  · push Not at hJ
    have below : ∀ k, 1 ≤ k → tval β f k < 1 := fun k hk =>
      lt_of_le_of_ne (hle k) (hJ k hk)
    apply tfin.subset
    rintro _ ⟨k, rfl⟩
    exact ⟨k, (follow (k + 1) (fun j hj _ => below j hj) k (by omega)).symm⟩

end BP
