import SR.Forget

/-!
Ohnaka–Watanabe (arXiv 2003.10721): r₁ = (48 + √10)/31 is the exponent of repetition of a
Sturmian word. Two cited facts enter as hypotheses: `HypF` (Bugeaud–Kim Lemma 7.6 and the lower
bound in OW's proof of Prop. 4.2) and `HypOW` (OW Thm 4.1 with Prop. 4.2).
-/
namespace SR
open Filter Topology

noncomputable section

/-- r(n, x): the length of the shortest prefix of x containing two occurrences of a word of
length n. -/
def r (n : ℕ) (x : ℕ → Bool) : ℕ :=
  sInf {m | ∃ i j, i < j ∧ j + n ≤ m ∧ ∀ l < n, x (i + l) = x (j + l)}

/-- Bugeaud–Kim exponent of repetition. -/
def rep (x : ℕ → Bool) : ℝ := liminf (fun n : ℕ => (r n x : ℝ) / n) atTop

def r1 : ℝ := (48 + Real.sqrt 10) / 31

/-- Cited fact (F): for a Sturmian word (bounded partial quotients) in case [2]_k for all k > K,
rep(x) = liminf_k min(A_k, B_k). -/
def HypF : Prop :=
  ∀ (a : ℕ → ℕ) (x : ℕ → Bool) (w : ℕ → List Bool) (K : ℕ),
    (∀ k, 1 ≤ k → 1 ≤ a k) → (∃ B, ∀ k, a k ≤ B) → IsSturmian a x →
    (∀ k, K < k → Case2 a x k (w k)) →
    rep x = liminf (fun k => Phi a ((w k).length : ℝ) k) atTop

/-- The digits of the block P(m) = (2,1,1)^m,2,1,1,1, position i counted from 1. -/
def bd (m i : ℕ) : ℕ := if i ≤ 3 * m + 3 then (if i % 3 = 1 then 2 else 1) else 1

/-- OW's periodic slopes [0; 1, P(N), P(N), …]. -/
def aper (N : ℕ) (k : ℕ) : ℕ := if k ≤ 1 then 1 else bd N ((k - 2) % (3 * N + 4) + 1)

/-- Cited fact (OW Thm 4.1 with Prop 4.2, K = 1, a₁ = 1): rep(x^{(N)}) → r₁. The words x^{(N)}
are in case [2]_k for all k ≥ 2 by `lemmaA`. -/
def HypOW : Prop := Tendsto (fun N => rep (xw (aper N))) atTop (𝓝 r1)

/-- End of block j: block j (j ≥ 1) occupies S (j-1) + 1, …, S j. -/
def S : ℕ → ℕ
  | 0 => 1
  | (j+1) => S j + (3 * (j+1) + 4)

lemma S_ge (j : ℕ) : j + 1 ≤ S j := by
  induction j with
  | zero => simp [S]
  | succ j ih => simp only [S]; omega

lemma S_mono {i j : ℕ} (h : i ≤ j) : S i ≤ S j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp only [S]; omega)

lemma S_pred (j : ℕ) (hj : 1 ≤ j) : S j = S (j-1) + (3 * j + 4) := by
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j-1, by omega⟩; simp [S]

lemma exS (k : ℕ) : ∃ j, k ≤ S j := ⟨k, by have := S_ge k; omega⟩

/-- Our slope [0; 1, P(1), P(2), P(3), …]. -/
def aour (k : ℕ) : ℕ := if k ≤ 1 then 1 else bd (Nat.find (exS k)) (k - S (Nat.find (exS k) - 1))

lemma bd_ge (m i : ℕ) : 1 ≤ bd m i := by unfold bd; split_ifs <;> omega
lemma bd_le (m i : ℕ) : bd m i ≤ 2 := by unfold bd; split_ifs <;> omega

lemma bd_eq {m m' i : ℕ} (h : i ≤ 3 * m + 3) (h' : i ≤ 3 * m' + 3) : bd m i = bd m' i := by
  unfold bd; rw [if_pos h, if_pos h']

lemma aour_blk (j i : ℕ) (hj : 1 ≤ j) (hi : 1 ≤ i) (hi' : i ≤ 3 * j + 4) :
    aour (S (j-1) + i) = bd j i := by
  have hS : S j = S (j-1) + (3 * j + 4) := by
    obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j-1, by omega⟩; simp [S]
  have h2 : ¬ (S (j-1) + i ≤ 1) := by have := S_ge (j-1); omega
  have hf : Nat.find (exS (S (j-1) + i)) = j := by
    rw [Nat.find_eq_iff]
    refine ⟨by omega, fun n hn => ?_⟩
    have := S_mono (show n ≤ j - 1 by omega); omega
  unfold aour; rw [if_neg h2, hf]; congr 1; omega

lemma aper_blk (N r M : ℕ) (hr : r < 3 * N + 4) (hM : 3 * N + 4 ∣ M) :
    aper N (2 + r + M) = bd N (r + 1) := by
  unfold aper
  rw [if_neg (by omega)]
  congr 2
  obtain ⟨c, rfl⟩ := hM
  rw [show 2 + r + (3 * N + 4) * c - 2 = r + (3 * N + 4) * c by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hr]

lemma aour_pos : ∀ k, 1 ≤ k → 1 ≤ aour k := by
  intro k _; unfold aour; split_ifs
  · exact le_rfl
  · exact bd_ge _ _
lemma aper_pos (N : ℕ) : ∀ k, 1 ≤ k → 1 ≤ aper N k := by
  intro k _; unfold aper; split_ifs
  · exact le_rfl
  · exact bd_ge _ _
lemma aour_bdd : ∃ B, ∀ k, aour k ≤ B := ⟨2, fun k => by unfold aour; split_ifs; omega; exact bd_le _ _⟩
lemma aper_bdd (N : ℕ) : ∃ B, ∀ k, aper N k ≤ B := ⟨2, fun k => by unfold aper; split_ifs; omega; exact bd_le _ _⟩

/-- Φ_k along our word x = M₁ M₀ M₁ M₂ ⋯ (W_k = F_{k-2}). -/
def PhiW (a : ℕ → ℕ) (k : ℕ) : ℝ := Phi a (wl a k) k

lemma agree {a a' : ℕ → ℕ} (ha : ∀ k, 1 ≤ k → 1 ≤ a k) (ha' : ∀ k, 1 ≤ k → 1 ≤ a' k)
    (k k' D : ℕ) (hk : D + 2 ≤ k) (hk' : D + 2 ≤ k') (hag : ∀ d < D, a (k - d) = a' (k' - d)) :
    |PhiW a k - PhiW a' k'| ≤ 200 * (D + 2) * (3/4 : ℝ) ^ D := by
  have := forget ha ha' (k - D) (k' - D) D (by omega) (by omega) (fun n h1 h2 => by
    have := hag (D - n) (by omega)
    rw [show k - (D - n) = k - D + n by omega, show k' - (D - n) = k' - D + n by omega] at this
    exact this)
  rw [show k - D + D = k by omega, show k' - D + D = k' by omega] at this
  exact this

lemma phi_bounds {η t : ℝ} (h0 : 0 ≤ η) (t0 : 0 ≤ t) : 1 ≤ phi η t ∧ phi η t ≤ 2 := by
  unfold phi
  have a1 : 0 ≤ (1 + η) / (t + 1 + η) := by positivity
  have a2 : (1 + η) / (t + 1 + η) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have b1 : 0 ≤ (t + η) / (1 + η) := by positivity
  constructor
  · exact le_min (by linarith) (by linarith)
  · exact (min_le_left _ _).trans (by linarith)

lemma PhiW_bounds {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ k → 1 ≤ a k) (k : ℕ) :
    1 ≤ PhiW a k ∧ PhiW a k ≤ 2 := by
  unfold PhiW Phi
  exact phi_bounds (eta_nonneg ha k) (div_nonneg (by unfold wl; positivity) (le_of_lt (qpos' ha k)))

lemma bdd_le {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ k → 1 ≤ a k) :
    IsBoundedUnder (· ≤ ·) atTop (PhiW a) := isBoundedUnder_of ⟨2, fun k => (PhiW_bounds ha k).2⟩
lemma bdd_ge {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ k → 1 ≤ a k) :
    IsBoundedUnder (· ≥ ·) atTop (PhiW a) := isBoundedUnder_of ⟨1, fun k => (PhiW_bounds ha k).1⟩

lemma rep_eq (hF : HypF) {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ k → 1 ≤ a k) (hb : ∃ B, ∀ k, a k ≤ B) :
    rep (xw a) = liminf (PhiW a) atTop :=
  hF a (xw a) (fun k => F a (k-2)) 1 ha hb (sturmian ha) (fun k hk => lemmaA ha k (by omega))

lemma decay : Tendsto (fun D : ℕ => 200 * ((D:ℝ) + 2) * (3/4 : ℝ) ^ D) atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := (3/4:ℝ)) (by norm_num [abs_of_pos])
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3/4:ℝ)) (by norm_num) (by norm_num)
  have := (h1.const_mul 200).add (h2.const_mul 400)
  simp only [pow_one, mul_zero, add_zero] at this
  refine this.congr (fun D => ?_)
  ring

/-- Alignment used for the upper bound: every position k' of x^{(N)} has a position k ≥ S N of
our word whose last 3N+4 digits agree with those before k'. -/
lemma align_up (N k' : ℕ) (hN : 2 ≤ N) (hk' : 2 + 2 * (3 * N + 4) ≤ k') :
    ∃ k, S N ≤ k ∧ 3 * N + 4 + 2 ≤ k ∧ ∀ d < 3 * N + 4, aour (k - d) = aper N (k' - d) := by
  have hSN := S_pred N (by omega)
  have hS1 := S_ge (N - 1)
  obtain ⟨r, hr⟩ : ∃ r, r = (k' - 2) % (3 * N + 4) := ⟨_, rfl⟩
  have hrlt : r < 3 * N + 4 := by rw [hr]; exact Nat.mod_lt _ (by omega)
  obtain ⟨M, hM⟩ : ∃ M, M = k' - 2 - r := ⟨_, rfl⟩
  have hdvd : 3 * N + 4 ∣ M := by rw [hM, hr]; exact Nat.dvd_sub_mod _
  have hMge : 3 * N + 4 ≤ M := by
    have : r ≤ k' - 2 := by rw [hr]; exact Nat.mod_le _ _
    omega
  have hdvd' : 3 * N + 4 ∣ M - (3 * N + 4) := Nat.dvd_sub hdvd (dvd_refl _)
  have hk'e : k' = 2 + r + M := by omega
  by_cases hp3 : r + 1 ≤ 3 * N + 3
  · refine ⟨S N + (r + 1), by omega, by omega, fun d hd => ?_⟩
    by_cases hdp : d < r + 1
    · rw [show S N + (r + 1) - d = S (N + 1 - 1) + (r + 1 - d) by simp; omega,
        aour_blk (N+1) (r + 1 - d) (by omega) (by omega) (by omega),
        show k' - d = 2 + (r - d) + M by omega, aper_blk N _ _ (by omega) hdvd,
        show r - d + 1 = r + 1 - d by omega]
      exact bd_eq (by omega) (by omega)
    · rw [show S N + (r + 1) - d = S (N - 1) + (3 * N + 4 - (d - (r + 1))) by omega,
        aour_blk N _ (by omega) (by omega) (by omega),
        show k' - d = 2 + (3 * N + 4 - 1 - (d - (r + 1))) + (M - (3 * N + 4)) by omega,
        aper_blk N _ _ (by omega) hdvd']
      congr 1; omega
  · refine ⟨S N, le_rfl, by omega, fun d hd => ?_⟩
    rw [show S N - d = S (N - 1) + (3 * N + 4 - d) by omega,
      aour_blk N _ (by omega) (by omega) (by omega),
      show k' - d = 2 + (r - d) + M by omega, aper_blk N _ _ (by omega) hdvd]
    congr 1; omega

/-- Alignment used for the lower bound. -/
lemma align_low (k j : ℕ) (hj : 3 ≤ j) (h1 : S (j-1) < k) (h2 : k ≤ S j) :
    ∃ N D, j - 1 ≤ N ∧ 3 * j + 1 ≤ D ∧ D + 2 ≤ k ∧
      ∀ K0, ∃ k', K0 ≤ k' ∧ D + 2 ≤ k' ∧ ∀ d < D, aour (k - d) = aper N (k' - d) := by
  have hSj := S_pred j (by omega)
  have hSj1 := S_pred (j-1) (by omega)
  have hS2 := S_ge (j - 1 - 1)
  obtain ⟨i, hi⟩ : ∃ i, i = k - S (j-1) := ⟨_, rfl⟩
  by_cases hiA : i ≤ 3 * j
  · refine ⟨j - 1, 3 * (j - 1) + 4, le_rfl, by omega, by omega, fun K0 => ?_⟩
    obtain ⟨M, hM⟩ : ∃ M, M = (3 * (j - 1) + 4) * (K0 + 1) := ⟨_, rfl⟩
    have hdvd : 3 * (j - 1) + 4 ∣ M := ⟨K0 + 1, hM⟩
    have hMge : 3 * (j - 1) + 4 ≤ M := by rw [hM]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hMge2 : K0 + 1 ≤ M := by rw [hM]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hdvd' : 3 * (j - 1) + 4 ∣ M - (3 * (j - 1) + 4) := Nat.dvd_sub hdvd (dvd_refl _)
    refine ⟨2 + (i - 1) + M, by omega, by omega, fun d hd => ?_⟩
    by_cases hdi : d < i
    · rw [show k - d = S (j-1) + (i - d) by omega, aour_blk j _ (by omega) (by omega) (by omega),
        show 2 + (i - 1) + M - d = 2 + (i - 1 - d) + M by omega,
        aper_blk (j-1) _ _ (by omega) hdvd, show i - 1 - d + 1 = i - d by omega]
      exact bd_eq (by omega) (by omega)
    · rw [show k - d = S (j - 1 - 1) + (3 * (j - 1) + 4 - (d - i)) by omega,
        aour_blk (j-1) _ (by omega) (by omega) (by omega),
        show 2 + (i - 1) + M - d = 2 + (3 * (j - 1) + 4 - 1 - (d - i)) + (M - (3 * (j - 1) + 4)) by omega,
        aper_blk (j-1) _ _ (by omega) hdvd']
      congr 1; omega
  · refine ⟨j, i, by omega, by omega, by omega, fun K0 => ?_⟩
    obtain ⟨M, hM⟩ : ∃ M, M = (3 * j + 4) * (K0 + 1) := ⟨_, rfl⟩
    have hdvd : 3 * j + 4 ∣ M := ⟨K0 + 1, hM⟩
    have hMge : 3 * j + 4 ≤ M := by rw [hM]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hMge2 : K0 + 1 ≤ M := by rw [hM]; exact Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨2 + (i - 1) + M, by omega, by omega, fun d hd => ?_⟩
    rw [show k - d = S (j-1) + (i - d) by omega, aour_blk j _ (by omega) (by omega) (by omega),
      show 2 + (i - 1) + M - d = 2 + (i - 1 - d) + M by omega,
      aper_blk j _ _ (by omega) hdvd, show i - 1 - d + 1 = i - d by omega]

/-- Main theorem: from the two cited facts, rep(x) = r₁ for x = M₁ M₀ M₁ M₂ ⋯ of slope
[0; 1, P(1), P(2), P(3), …]. -/
theorem rep_eq_r1 (hF : HypF) (hOW : HypOW) : rep (xw aour) = r1 := by
  rw [rep_eq hF aour_pos aour_bdd]
  have hN : ∀ N, rep (xw (aper N)) = liminf (PhiW (aper N)) atTop :=
    fun N => rep_eq hF (aper_pos N) (aper_bdd N)
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hε3 : 0 < ε / 3 := by linarith
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((tendsto_order.1 hOW).2 (r1 + ε/3) (by linarith))
    obtain ⟨D1, hD1⟩ := eventually_atTop.1 ((tendsto_order.1 decay).2 (ε/3) hε3)
    have hfreq : ∃ᶠ k in atTop, PhiW aour k ≤ r1 + 2 * ε / 3 := by
      rw [frequently_atTop]
      intro k0
      obtain ⟨N, hNge⟩ : ∃ N, N = N1 + D1 + k0 + 2 := ⟨_, rfl⟩
      have hrep : rep (xw (aper N)) < r1 + ε/3 := hN1 N (by omega)
      rw [hN N] at hrep
      have hfr : ∃ᶠ k' in atTop, PhiW (aper N) k' < r1 + ε/3 :=
        frequently_lt_of_liminf_lt (bdd_le (aper_pos N)).isCoboundedUnder_flip hrep
      obtain ⟨k', hk'1, hk'2⟩ := frequently_atTop.1 hfr (2 + 2 * (3 * N + 4))
      obtain ⟨k, hk1, hk2, hag⟩ := align_up N k' (by omega) hk'1
      have hd := agree aour_pos (aper_pos N) k k' (3 * N + 4) hk2 (by omega) hag
      have hb := hD1 (3 * N + 4) (by omega)
      push_cast at hb hd
      refine ⟨k, by have := S_ge N; omega, ?_⟩
      have := abs_sub_le_iff.1 hd
      linarith
    calc liminf (PhiW aour) atTop ≤ r1 + 2 * ε / 3 :=
          liminf_le_of_frequently_le hfreq (bdd_ge aour_pos)
      _ < r1 + ε := by linarith
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hε3 : 0 < ε / 3 := by linarith
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((tendsto_order.1 hOW).1 (r1 - ε/3) (by linarith))
    obtain ⟨D0, hD0⟩ := eventually_atTop.1 ((tendsto_order.1 decay).2 (ε/3) hε3)
    have hev : ∀ᶠ k in atTop, r1 - 2 * ε / 3 ≤ PhiW aour k := by
      rw [eventually_atTop]
      refine ⟨S (N0 + D0 + 3) + 1, fun k hk => ?_⟩
      obtain ⟨j, hj⟩ : ∃ j, j = Nat.find (exS k) := ⟨_, rfl⟩
      have hj1 : k ≤ S j := by rw [hj]; exact Nat.find_spec (exS k)
      have hjbig : N0 + D0 + 4 ≤ j := by
        by_contra hc
        have := S_mono (show j ≤ N0 + D0 + 3 by omega)
        omega
      have hj2 : S (j-1) < k := by
        have := Nat.find_min (exS k) (show j - 1 < Nat.find (exS k) by omega)
        omega
      obtain ⟨N, D, hNj, hDj, hkD, hk'⟩ := align_low k j (by omega) hj2 hj1
      have hrep : r1 - ε/3 < rep (xw (aper N)) := hN0 N (by omega)
      rw [hN N] at hrep
      obtain ⟨K0, hK0⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hrep (bdd_ge (aper_pos N)))
      obtain ⟨k', hk'1, hk'2, hag⟩ := hk' K0
      have hd := agree aour_pos (aper_pos N) k k' D hkD hk'2 hag
      have hb := hD0 D (by omega)
      have hv := hK0 k' hk'1
      have := abs_sub_le_iff.1 hd
      linarith
    have := le_liminf_of_le (bdd_le aour_pos).isCoboundedUnder_flip hev
    linarith

end
end SR
