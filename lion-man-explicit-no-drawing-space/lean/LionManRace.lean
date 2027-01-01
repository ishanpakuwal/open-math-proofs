import Mathlib

namespace LionMan

lemma L1 (K M J : ℝ) (hK : 2 ≤ K) (hM : K + 1 ≤ M) (hJ : 1 ≤ J) :
    1/M + 1/(2*M^2) ≤ 1/K - 1/(8*K^2*J) := by
  have hK0 : 0 < K := by linarith
  have hM0 : 0 < M := by linarith
  have hJ0 : 0 < J := by linarith
  have hB : 8*K*M*(M-K) - 4*K^2 - M^2 > 0 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ M - K - 1) (by nlinarith : (0:ℝ) ≤ 8*K*M - M)]
  have hB' : 0 ≤ 8*K*M*(M-K) - 4*K^2 := by nlinarith
  have hI : J*(8*K*M*(M-K) - 4*K^2) - M^2 > 0 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ J - 1) hB']
  rw [div_add_div _ _ (by positivity) (by positivity), div_sub_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 * (8 * K ^ 2 * J) - K * 1) * (M * (2 * M ^ 2)) - (1 * (2 * M ^ 2) + M * 1) * (K * (8 * K ^ 2 * J))
      = 2*K*M*(J*(8*K*M*(M-K) - 4*K^2) - M^2) := by ring
  nlinarith [mul_pos (mul_pos hK0 hM0) hI]

-- k > m (T side): 1/K ≤ 1/(M+1) < 1/M - 1/(8M^2)
lemma L2 (K M : ℝ) (hM : 2 ≤ M) (hK : M + 1 ≤ K) : 1/K < 1/M - 1/(8*M^2) := by
  have hM0 : 0 < M := by linarith
  have hK0 : 0 < K := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ K - M - 1) (by nlinarith : (0:ℝ) ≤ 8*M^2 - M)]

-- k > m (S side)
lemma L4 (K M J : ℝ) (hM : 2 ≤ M) (hK : M + 1 ≤ K) (hJ : 1 ≤ J) :
    1/K + 1/(8*K^2*J) ≤ 1/M - 1/(2*M^2) := by
  have hM0 : 0 < M := by linarith
  have hK0 : 0 < K := by linarith
  have hJ0 : 0 < J := by linarith
  -- 1/(8K^2 J) ≤ 1/(8K^2)
  have h1 : 1/(8*K^2*J) ≤ 1/(8*K^2) := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith [sq_nonneg K]
  have h2 : 1/K + 1/(8*K^2) ≤ 1/M - 1/(2*M^2) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hB : 8*K*M*(K-M) - 4*K^2 - M^2 > 0 := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ K - M - 1) (by nlinarith : (0:ℝ) ≤ 8*K*M - 4*K),
        mul_nonneg (by linarith : (0:ℝ) ≤ M - 2) (by linarith : (0:ℝ) ≤ K)]
    have : (1 * (2 * M ^ 2) - M * 1) * (K * (8 * K ^ 2)) - (1 * (8 * K ^ 2) + K * 1) * (M * (2 * M ^ 2))
        = 2*K*M*(8*K*M*(K-M) - 4*K^2 - M^2) := by ring
    nlinarith [mul_pos (mul_pos hK0 hM0) hB]
  linarith

-- k < m (S side): 1/K > 1/M + 1/(8M^2)
lemma L3 (K M : ℝ) (hK : 1 ≤ K) (hM : K + 1 ≤ M) : 1/M + 1/(8*M^2) < 1/K := by
  have hM0 : 0 < M := by linarith
  have hK0 : 0 < K := by linarith
  rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ M - K - 1) (by positivity : (0:ℝ) ≤ 8*M^2)]


def S : Set ℝ := {x | ∃ m : ℕ, 2 ≤ m ∧
  (x = 1/(m:ℝ) ∨ ∃ n : ℕ, 1 ≤ n ∧ x = 1/(m:ℝ) + 1/(8*(m:ℝ)^2*n))}
def T : Set ℝ := {x | ∃ m : ℕ, 2 ≤ m ∧
  (x = 1/(m:ℝ) ∨ ∃ n : ℕ, 1 ≤ n ∧ x = 1/(m:ℝ) - 1/(8*(m:ℝ)^2*n))}

lemma gap (M N J : ℝ) (hM : 0 < M) (hN : 1 ≤ N) (hJ : N + 1 ≤ J) :
    1/(16*M^2*N^2) ≤ 1/(8*M^2*N) - 1/(8*M^2*J) := by
  have hN0 : 0 < N := by linarith
  have hJ0 : 0 < J := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 * (8 * M ^ 2 * J) - 8 * M ^ 2 * N * 1) * (16 * M ^ 2 * N ^ 2) - 1 * (8 * M ^ 2 * N * (8 * M ^ 2 * J))
      = 64*M^4*N*(2*N*(J-N) - J) := by ring
  have h2 : 0 ≤ 2*N*(J-N) - J := by nlinarith
  nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 64*M^4*N) h2]

lemma mono (M N J : ℝ) (hM : 0 < M) (hJ : 1 ≤ J) (h : J ≤ N) :
    1/(8*M^2*N) ≤ 1/(8*M^2*J) := by
  apply one_div_le_one_div_of_le (by positivity); nlinarith [sq_nonneg M]

lemma small (M N : ℝ) (hM : 0 < M) (hN : 1 ≤ N) : 1/(8*M^2*N) ≤ 1/(8*M^2) := by
  apply one_div_le_one_div_of_le (by positivity); nlinarith [sq_nonneg M, mul_pos hM hM]

lemma dl (M N : ℝ) (hM : 0 < M) (hN : 1 ≤ N) : 1/(16*M^2*N^2) ≤ 1/(8*M^2*N) := by
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg M) (by linarith : (0:ℝ) ≤ N)) (by linarith : (0:ℝ) ≤ 2*N-1)]

lemma d2 (M N : ℝ) (hM : 0 < M) (hN : 1 ≤ N) : 1/(16*M^2*N^2) ≤ 1/(2*M^2) := by
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_nonneg (sq_nonneg M) (by nlinarith : (0:ℝ) ≤ 16*N^2-2)]

/-- points of T are not right limits of T -/
lemma T_iso (c : ℝ) (hc : c ∈ T) : ∃ δ > 0, ∀ x ∈ T, c < x → c + δ ≤ x := by
  obtain ⟨m, hm, hc⟩ := hc
  have hM : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hM0 : (0:ℝ) < m := by linarith
  -- uniform description: c = 1/m - e, with 0 ≤ e ≤ 1/(8m^2), δ = 1/(16 m^2 N^2)
  obtain ⟨N, hN, e, he0, heN, hce, hcase⟩ : ∃ N : ℝ, 1 ≤ N ∧ ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1/(8*(m:ℝ)^2*N) ∧ c = 1/(m:ℝ) - e ∧
      (e = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ (N:ℝ) = n ∧ e = 1/(8*(m:ℝ)^2*n)) := by
    rcases hc with hc | ⟨n, hn, hc⟩
    · exact ⟨1, le_refl _, 0, le_refl _, by positivity, by rw [hc]; ring, Or.inl rfl⟩
    · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      exact ⟨n, hn', 1/(8*(m:ℝ)^2*n), by positivity, le_refl _, hc, Or.inr ⟨n, hn, rfl, rfl⟩⟩
  refine ⟨1/(16*(m:ℝ)^2*N^2), by positivity, ?_⟩
  intro x hx hcx
  have hδ1 := dl m N hM0 hN
  have hδ2 := d2 m N hM0 hN
  have hes := small m N hM0 hN
  obtain ⟨k, hk, hx⟩ := hx
  have hK : (2:ℝ) ≤ k := by exact_mod_cast hk
  rcases lt_trichotomy k m with hkm | hkm | hkm
  · have hKM : (k:ℝ) + 1 ≤ m := by exact_mod_cast hkm
    have hlow : 1/(m:ℝ) + 1/(2*(m:ℝ)^2) ≤ x := by
      rcases hx with hx | ⟨j, hj, hx⟩
      · have := L1 k m 1 hK hKM (le_refl _)
        have : (0:ℝ) < 1/(8*(k:ℝ)^2*1) := by positivity
        linarith
      · have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
        have := L1 k m j hK hKM hj'
        linarith
    linarith
  · subst hkm
    rcases hcase with he | ⟨n, hn, hNn, he⟩
    · rcases hx with hx | ⟨j, hj, hx⟩
      · linarith
      · have : (0:ℝ) < 1/(8*(k:ℝ)^2*j) := by
          have : (1:ℝ) ≤ j := by exact_mod_cast hj
          positivity
        linarith
    · rcases hx with hx | ⟨j, hj, hx⟩
      · rw [← hNn] at he; linarith
      · have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
        have hJN : (N:ℝ) + 1 ≤ j := by
          by_contra hcon
          have hjn : j ≤ n := by
            have : (j:ℝ) < n + 1 := by rw [← hNn]; linarith
            have : j < n + 1 := by exact_mod_cast this
            omega
          have := mono k N j hM0 hj' (by rw [hNn]; exact_mod_cast hjn)
          rw [← hNn] at he
          linarith
        have := gap k N j hM0 hN hJN
        rw [← hNn] at he
        linarith
  · have hKM : (m:ℝ) + 1 ≤ k := by exact_mod_cast hkm
    have h2 := L2 k m hM hKM
    have hup : x ≤ 1/(k:ℝ) := by
      rcases hx with hx | ⟨j, hj, hx⟩
      · linarith
      · have : (1:ℝ) ≤ j := by exact_mod_cast hj
        have : (0:ℝ) < 1/(8*(k:ℝ)^2*j) := by positivity
        linarith
    linarith

/-- points of S are not left limits of S -/
lemma S_iso (c : ℝ) (hc : c ∈ S) : ∃ δ > 0, ∀ x ∈ S, x < c → x ≤ c - δ := by
  obtain ⟨m, hm, hc⟩ := hc
  have hM : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hM0 : (0:ℝ) < m := by linarith
  obtain ⟨N, hN, e, he0, heN, hce, hcase⟩ : ∃ N : ℝ, 1 ≤ N ∧ ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1/(8*(m:ℝ)^2*N) ∧ c = 1/(m:ℝ) + e ∧
      (e = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ (N:ℝ) = n ∧ e = 1/(8*(m:ℝ)^2*n)) := by
    rcases hc with hc | ⟨n, hn, hc⟩
    · exact ⟨1, le_refl _, 0, le_refl _, by positivity, by rw [hc]; ring, Or.inl rfl⟩
    · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      exact ⟨n, hn', 1/(8*(m:ℝ)^2*n), by positivity, le_refl _, hc, Or.inr ⟨n, hn, rfl, rfl⟩⟩
  refine ⟨1/(16*(m:ℝ)^2*N^2), by positivity, ?_⟩
  intro x hx hcx
  have hδ1 := dl m N hM0 hN
  have hδ2 := d2 m N hM0 hN
  have hes := small m N hM0 hN
  obtain ⟨k, hk, hx⟩ := hx
  have hK : (2:ℝ) ≤ k := by exact_mod_cast hk
  rcases lt_trichotomy k m with hkm | hkm | hkm
  · have hKM : (k:ℝ) + 1 ≤ m := by exact_mod_cast hkm
    have h3 := L3 k m (by linarith) hKM
    have hlow : 1/(k:ℝ) ≤ x := by
      rcases hx with hx | ⟨j, hj, hx⟩
      · linarith
      · have : (1:ℝ) ≤ j := by exact_mod_cast hj
        have : (0:ℝ) < 1/(8*(k:ℝ)^2*j) := by positivity
        linarith
    linarith
  · subst hkm
    rcases hcase with he | ⟨n, hn, hNn, he⟩
    · rcases hx with hx | ⟨j, hj, hx⟩
      · linarith
      · have : (0:ℝ) < 1/(8*(k:ℝ)^2*j) := by
          have : (1:ℝ) ≤ j := by exact_mod_cast hj
          positivity
        linarith
    · rcases hx with hx | ⟨j, hj, hx⟩
      · rw [← hNn] at he; linarith
      · have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
        have hJN : (N:ℝ) + 1 ≤ j := by
          by_contra hcon
          have hjn : j ≤ n := by
            have : (j:ℝ) < n + 1 := by rw [← hNn]; linarith
            have : j < n + 1 := by exact_mod_cast this
            omega
          have := mono k N j hM0 hj' (by rw [hNn]; exact_mod_cast hjn)
          rw [← hNn] at he
          linarith
        have := gap k N j hM0 hN hJN
        rw [← hNn] at he
        linarith
  · have hKM : (m:ℝ) + 1 ≤ k := by exact_mod_cast hkm
    have hup : x ≤ 1/(k:ℝ) + 1/(8*(k:ℝ)^2*1) := by
      rcases hx with hx | ⟨j, hj, hx⟩
      · have : (0:ℝ) < 1/(8*(k:ℝ)^2*1) := by positivity
        linarith
      · have : (1:ℝ) ≤ j := by exact_mod_cast hj
        have := mono k j 1 (by linarith) (le_refl _) this
        linarith
    have := L4 k m 1 hM hKM (le_refl _)
    linarith


open Set

lemma T_rat {x : ℝ} (hx : x ∈ T) : ∃ q : ℚ, x = q := by
  obtain ⟨m, _, hx | ⟨n, _, hx⟩⟩ := hx
  · exact ⟨1/(m:ℚ), by rw [hx]; push_cast; ring⟩
  · exact ⟨1/(m:ℚ) - 1/(8*(m:ℚ)^2*n), by rw [hx]; push_cast; ring⟩

lemma S_rat {x : ℝ} (hx : x ∈ S) : ∃ q : ℚ, x = q := by
  obtain ⟨m, _, hx | ⟨n, _, hx⟩⟩ := hx
  · exact ⟨1/(m:ℚ), by rw [hx]; push_cast; ring⟩
  · exact ⟨1/(m:ℚ) + 1/(8*(m:ℚ)^2*n), by rw [hx]; push_cast; ring⟩

lemma exists_not_rat (t0 : ℝ) (ht : 0 < t0) (P : Set ℝ) (hP : ∀ x ∈ P, ∃ q : ℚ, x = q) :
    ∃ x ∈ Ioc 0 t0, x ∉ P := by
  obtain ⟨r, hr, h1, h2⟩ := exists_irrational_btwn ht
  refine ⟨r, ⟨h1, h2.le⟩, fun hrP => ?_⟩
  obtain ⟨q, hq⟩ := hP r hrP
  exact hr ⟨q, hq.symm⟩

lemma exists_m (v : ℝ) (hv : 0 < v) : ∃ m : ℕ, 2 ≤ m ∧ 1/(m:ℝ) < v := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1/v)
  refine ⟨n+2, by omega, ?_⟩
  have h1 : (0:ℝ) < 1/v := by positivity
  rw [div_lt_iff₀ (by positivity)]
  have : (1:ℝ)/v < (n:ℝ) + 2 := by linarith
  rw [div_lt_iff₀ hv] at this
  push_cast; linarith

lemma exists_n (m : ℕ) (hm : 2 ≤ m) (d : ℝ) (hd : 0 < d) :
    ∃ n : ℕ, 1 ≤ n ∧ 1/(8*(m:ℝ)^2*n) < d := by
  have hM : (0:ℝ) < m := by have : (2:ℝ) ≤ m := by exact_mod_cast hm
                            linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1/(8*(m:ℝ)^2*d))
  have hpos : (0:ℝ) < 1/(8*(m:ℝ)^2*d) := by positivity
  have hn0 : (0:ℝ) < n := lt_trans hpos hn
  refine ⟨n, by exact_mod_cast hn0, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hn
  nlinarith

/-- No continuous f on [0,t0] with f 0 = 0 maps B = (0,1) \ T into A = (0,1) \ S. -/
theorem no_map_B_to_A (t0 : ℝ) (ht : 0 < t0) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 t0))
    (h0 : f 0 = 0) (h : ∀ x ∈ Ioc 0 t0, x ∉ T → f x ∈ Ioo 0 1 \ S) : False := by
  obtain ⟨x1, hx1, hx1T⟩ := exists_not_rat t0 ht T (fun x hx => T_rat hx)
  have hfx1 := (h x1 hx1 hx1T).1.1
  obtain ⟨m, hm, hq⟩ := exists_m (f x1) hfx1
  set q : ℝ := 1/(m:ℝ) with hqdef
  have hM : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hq0 : 0 < q := by positivity
  have hqS : q ∈ S := ⟨m, hm, Or.inl rfl⟩
  have hf1 : ContinuousOn f (Icc 0 x1) := hf.mono (Icc_subset_Icc le_rfl hx1.2)
  set K := Icc 0 x1 ∩ f ⁻¹' {q} with hKdef
  have hKc : IsClosed K := hf1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hKne : K.Nonempty := by
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hx1.1.le hf1 ⟨by rw [h0]; exact hq0.le, hq.le⟩
    exact ⟨y, hy, hfy⟩
  have hKb : BddAbove K := bddAbove_Icc.mono inter_subset_left
  set c := sSup K
  have hcK : c ∈ K := hKc.csSup_mem hKne hKb
  have hfc : f c = q := hcK.2
  have hc0 : 0 < c := by
    rcases eq_or_lt_of_le hcK.1.1 with h' | h'
    · rw [← h', h0] at hfc; linarith
    · exact h'
  have hcx1 : c < x1 := by
    rcases eq_or_lt_of_le hcK.1.2 with h' | h'
    · rw [h'] at hfc; linarith
    · exact h'
  have hcT : c ∈ T := by
    by_contra hcT
    exact (h c ⟨hc0, hcK.1.2.trans hx1.2⟩ hcT).2 (hfc ▸ hqS)
  have hgt : ∀ x ∈ Ioc c x1, q < f x := by
    intro x hx
    by_contra hle; push Not at hle
    have hfx : ContinuousOn f (Icc x x1) := hf1.mono (Icc_subset_Icc (hc0.le.trans hx.1.le) le_rfl)
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hx.2 hfx ⟨hle, hq.le⟩
    have hyK : y ∈ K := ⟨⟨(hc0.le.trans hx.1.le).trans hy.1, hy.2⟩, hfy⟩
    have := le_csSup hKb hyK
    linarith [hx.1, hy.1]
  obtain ⟨δ, hδ, hiso⟩ := T_iso c hcT
  set p := c + min (δ/2) (x1 - c)
  have hmin0 : 0 < min (δ/2) (x1 - c) := lt_min (by linarith) (by linarith)
  have hp1 : c < p := by linarith
  have hp2 : p ≤ x1 := by linarith [min_le_right (δ/2) (x1 - c)]
  have hp3 : p < c + δ := by linarith [min_le_left (δ/2) (x1 - c)]
  have hfp := hgt p ⟨hp1, hp2⟩
  obtain ⟨n, hn, hnd⟩ := exists_n m hm (f p - q) (by linarith)
  set qn := q + 1/(8*(m:ℝ)^2*n) with hqndef
  have hqnS : qn ∈ S := ⟨m, hm, Or.inr ⟨n, hn, rfl⟩⟩
  have hpos : (0:ℝ) < 1/(8*(m:ℝ)^2*n) := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hcp : ContinuousOn f (Icc c p) := hf1.mono (Icc_subset_Icc hc0.le hp2)
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hp1.le hcp (show qn ∈ Icc (f c) (f p) from ⟨by linarith [hfc, hqndef], by linarith [hqndef]⟩)
  have hxc : c < x := by
    rcases eq_or_lt_of_le hx.1 with h' | h'
    · rw [← h', hfc] at hfx; linarith [hqndef]
    · exact h'
  have hxT : x ∉ T := fun hxT => by linarith [hiso x hxT hxc, hx.2]
  exact (h x ⟨hc0.trans hxc, hx.2.trans (hp2.trans hx1.2)⟩ hxT).2 (by rw [hfx]; exact hqnS)

/-- No continuous f on [0,t0] with f 0 = 0 maps A = (0,1) \ S into B = (0,1) \ T. -/
theorem no_map_A_to_B (t0 : ℝ) (ht : 0 < t0) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 t0))
    (h0 : f 0 = 0) (h : ∀ x ∈ Ioc 0 t0, x ∉ S → f x ∈ Ioo 0 1 \ T) : False := by
  obtain ⟨x1, hx1, hx1S⟩ := exists_not_rat t0 ht S (fun x hx => S_rat hx)
  have hfx1 := (h x1 hx1 hx1S).1.1
  obtain ⟨m, hm, hq⟩ := exists_m (f x1) hfx1
  set q : ℝ := 1/(m:ℝ) with hqdef
  have hM : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hM0 : (0:ℝ) < m := by linarith
  have hq0 : 0 < q := by positivity
  have hqT : q ∈ T := ⟨m, hm, Or.inl rfl⟩
  have hf1 : ContinuousOn f (Icc 0 x1) := hf.mono (Icc_subset_Icc le_rfl hx1.2)
  set K := Icc 0 x1 ∩ f ⁻¹' {q} with hKdef
  have hKc : IsClosed K := hf1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hKne : K.Nonempty := by
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hx1.1.le hf1 ⟨by rw [h0]; exact hq0.le, hq.le⟩
    exact ⟨y, hy, hfy⟩
  have hKb : BddBelow K := bddBelow_Icc.mono inter_subset_left
  set d := sInf K
  have hdK : d ∈ K := hKc.csInf_mem hKne hKb
  have hfd : f d = q := hdK.2
  have hd0 : 0 < d := by
    rcases eq_or_lt_of_le hdK.1.1 with h' | h'
    · rw [← h', h0] at hfd; linarith
    · exact h'
  have hdS : d ∈ S := by
    by_contra hdS
    exact (h d ⟨hd0, hdK.1.2.trans hx1.2⟩ hdS).2 (hfd ▸ hqT)
  have hlt : ∀ x ∈ Ico 0 d, f x < q := by
    intro x hx
    by_contra hle; push Not at hle
    have hxx1 : x ≤ x1 := hx.2.le.trans hdK.1.2
    have hfx : ContinuousOn f (Icc 0 x) := hf1.mono (Icc_subset_Icc le_rfl hxx1)
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hx.1 hfx ⟨by rw [h0]; exact hq0.le, hle⟩
    have hyK : y ∈ K := ⟨⟨hy.1, hy.2.trans hxx1⟩, hfy⟩
    have := csInf_le hKb hyK
    linarith [hx.2, hy.2]
  obtain ⟨δ, hδ, hiso⟩ := S_iso d hdS
  set p := d - min (δ/2) d
  have hmin0 : 0 < min (δ/2) d := lt_min (by linarith) hd0
  have hp1 : p < d := by linarith
  have hp0 : 0 ≤ p := by linarith [min_le_right (δ/2) d]
  have hp3 : d - δ < p := by linarith [min_le_left (δ/2) d]
  have hfp := hlt p ⟨hp0, hp1⟩
  obtain ⟨n, hn, hnd⟩ := exists_n m hm (q - f p) (by linarith)
  set qn := q - 1/(8*(m:ℝ)^2*n) with hqndef
  have hqnT : qn ∈ T := ⟨m, hm, Or.inr ⟨n, hn, rfl⟩⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < 1/(8*(m:ℝ)^2*n) := by positivity
  have hqn0 : 0 < qn := by
    have h1 := small m n hM0 hn1
    have h2 : 1/(8*(m:ℝ)^2) < 1/(m:ℝ) := by
      apply one_div_lt_one_div_of_lt hM0; nlinarith
    show 0 < 1/(m:ℝ) - 1/(8*(m:ℝ)^2*n); linarith
  have hdp : ContinuousOn f (Icc p d) := hf1.mono (Icc_subset_Icc hp0 hdK.1.2)
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hp1.le hdp (show qn ∈ Icc (f p) (f d) from ⟨by linarith [hqndef], by linarith [hfd, hqndef]⟩)
  have hxd : x < d := by
    rcases eq_or_lt_of_le hx.2 with h' | h'
    · rw [h', hfd] at hfx; linarith [hqndef]
    · exact h'
  have hxS : x ∉ S := fun hxS => by linarith [hiso x hxS hxd, hx.1]
  have hx0 : 0 < x := by
    rcases eq_or_lt_of_le (hp0.trans hx.1) with h' | h'
    · rw [← h', h0] at hfx; linarith
    · exact h'
  exact (h x ⟨hx0, hx.2.trans (hdK.1.2.trans hx1.2)⟩ hxS).2 (by rw [hfx]; exact hqnT)


open Set Complex

/-- One half of the space: the unit arc {e^{ia} : 0 ≤ a ≤ 1} together with the radii
from the origin to e^{ia} for a ∈ U. -/
def side (U : Set ℝ) : Set ℂ :=
  {0} ∪ {z | ∃ r a : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ a ∧ a ≤ 1 ∧ z = r * exp (a * I) ∧ (r = 1 ∨ a ∈ U)}

/-- The space of Bollobás–Leader–Walters: side U, plus the reflection -side V. -/
def Xsp (U V : Set ℝ) : Set ℂ := side U ∪ {z | -z ∈ side V}

/-- A path at speed at most 1 in X starting at z0 (times t ≥ 0). -/
def ValidPath (X : Set ℂ) (z0 : ℂ) (p : ℝ → ℂ) : Prop :=
  p 0 = z0 ∧ (∀ t, 0 ≤ t → p t ∈ X) ∧ ∀ s t, 0 ≤ s → 0 ≤ t → ‖p s - p t‖ ≤ |s - t|

/-- A drawing strategy for the player starting at z1 against the player starting at z2,
in the race to the origin: it answers each opponent path with a path, without looking
ahead, and reaches 0 no later than the opponent whenever the opponent reaches 0. -/
def DrawingStrategy (X : Set ℂ) (z1 z2 : ℂ) (σ : (ℝ → ℂ) → (ℝ → ℂ)) : Prop :=
  (∀ q, ValidPath X z2 q → ValidPath X z1 (σ q)) ∧
  (∀ q q', ValidPath X z2 q → ValidPath X z2 q' → ∀ t, 0 ≤ t →
      (∀ s ∈ Icc 0 t, q s = q' s) → ∀ s ∈ Icc 0 t, σ q s = σ q' s) ∧
  (∀ q, ValidPath X z2 q → ∀ s, 0 ≤ s → q s = 0 → ∃ s' ∈ Icc 0 s, σ q s' = 0)

lemma exp_form (a : ℝ) : exp (a * I) = (Real.cos a : ℂ) + (Real.sin a : ℂ) * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]

lemma one_lt_pi_div_two : (1:ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]

lemma cos_pos_of (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : 0 < Real.cos a :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [one_lt_pi_div_two]⟩

lemma re_rexp (r a : ℝ) : ((r:ℂ) * exp (a * I)).re = r * Real.cos a := by
  rw [exp_form]
  simp only [mul_re, add_re, ofReal_re, ofReal_im, mul_im, I_re, I_im, add_im]; ring

lemma norm_rexp (r a : ℝ) (hr : 0 ≤ r) : ‖(r:ℂ) * exp (a * I)‖ = r := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr]

lemma arg_rexp (r a : ℝ) (hr : 0 < r) (h0 : 0 ≤ a) (h1 : a ≤ 1) : arg ((r:ℂ) * exp (a * I)) = a := by
  rw [exp_mul_I]
  exact arg_mul_cos_add_sin_mul_I hr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩

lemma side_re_pos {U : Set ℝ} {z : ℂ} (hz : z ∈ side U) (hz0 : z ≠ 0) : 0 < z.re := by
  rcases hz with hz | ⟨r, a, hr, _, ha0, ha1, rfl, _⟩
  · exact absurd hz hz0
  · rw [re_rexp]; exact mul_pos hr (cos_pos_of a ha0 ha1)

lemma side_struct {U : Set ℝ} {z : ℂ} (hz : z ∈ side U) (hz0 : z ≠ 0) :
    arg z ∈ Icc (0:ℝ) 1 ∧ ‖z‖ ≤ 1 ∧ (‖z‖ < 1 → arg z ∈ U) := by
  rcases hz with hz | ⟨r, a, hr, hr1, ha0, ha1, rfl, hU⟩
  · exact absurd hz hz0
  · rw [arg_rexp r a hr ha0 ha1, norm_rexp r a hr.le]
    refine ⟨⟨ha0, ha1⟩, hr1, fun h => ?_⟩
    rcases hU with h' | h'
    · linarith
    · exact h'

lemma Xsp_re {U V : Set ℝ} {z : ℂ} (hz : z ∈ Xsp U V) (hz0 : z ≠ 0) :
    (0 < z.re ∧ z ∈ side U) ∨ z.re < 0 := by
  rcases hz with hz | hz
  · exact Or.inl ⟨side_re_pos hz hz0, hz⟩
  · right
    have := side_re_pos hz (neg_ne_zero.mpr hz0)
    simp at this; linarith

lemma Xsp_neg {U V : Set ℝ} {z : ℂ} : -z ∈ Xsp U V ↔ z ∈ Xsp V U := by
  unfold Xsp; simp only [mem_union, mem_setOf_eq, neg_neg]; tauto

lemma exp_lip (s t : ℝ) : ‖exp (s * I) - exp (t * I)‖ ≤ |s - t| := by
  have h : exp (s * I) - exp (t * I) = exp (t * I) * (exp (I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← exp_add]; push_cast; ring_nf
  rw [h, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t)
  simpa [Real.norm_eq_abs] using this

/-- gluing two 1-Lipschitz pieces at a point -/
lemma glue (F : ℝ → ℂ) (L x : ℝ)
    (h1 : ∀ s t, L ≤ s → L ≤ t → s ≤ x → t ≤ x → ‖F s - F t‖ ≤ |s - t|)
    (h2 : ∀ s t, x ≤ s → x ≤ t → ‖F s - F t‖ ≤ |s - t|) :
    ∀ s t, L ≤ s → L ≤ t → ‖F s - F t‖ ≤ |s - t| := by
  have key : ∀ s t, L ≤ s → s ≤ x → x ≤ t → ‖F s - F t‖ ≤ |s - t| := by
    intro s t hL hs ht
    calc ‖F s - F t‖ = ‖(F s - F x) + (F x - F t)‖ := by ring_nf
      _ ≤ ‖F s - F x‖ + ‖F x - F t‖ := norm_add_le _ _
      _ ≤ |s - x| + |x - t| := add_le_add (h1 s x hL (hL.trans hs) hs le_rfl) (h2 x t le_rfl ht)
      _ = |s - t| := by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
                           abs_of_nonpos (by linarith)]; ring
  intro s t hLs hLt
  rcases le_total s x with hs | hs <;> rcases le_total t x with ht | ht
  · exact h1 s t hLs hLt hs ht
  · exact key s t hLs hs ht
  · rw [norm_sub_rev, abs_sub_comm]; exact key t s hLt ht hs
  · exact h2 s t hs ht

/-- B's basic path: run along the arc -e^{is} at full speed (stopping at angle 1). -/
noncomputable def qbase (s : ℝ) : ℂ := -exp ((min s 1 : ℝ) * I)

/-- B's path that runs along the arc until time x, then straight down the radius at angle x. -/
noncomputable def qdown (x s : ℝ) : ℂ :=
  if s ≤ x then -exp (s * I) else if s ≤ x + 1 then -(((1 - (s - x) : ℝ) : ℂ) * exp (x * I)) else 0

lemma qbase_valid (U V : Set ℝ) : ValidPath (Xsp U V) (-1) qbase := by
  refine ⟨by simp [qbase], fun t ht => ?_, fun s t _ _ => ?_⟩
  · right
    show -qbase t ∈ side V
    right
    refine ⟨1, min t 1, one_pos, le_rfl, le_min ht zero_le_one, min_le_right _ _, ?_, Or.inl rfl⟩
    simp [qbase]
  · unfold qbase
    rw [neg_sub_neg, norm_sub_rev]
    refine (exp_lip _ _).trans ?_
    have := abs_min_sub_min_le_max s 1 t 1
    simp only [sub_self, abs_zero] at this
    exact this.trans (max_le le_rfl (abs_nonneg _))

lemma qdown_valid (U V : Set ℝ) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hxV : x ∈ V) :
    ValidPath (Xsp U V) (-1) (qdown x) := by
  refine ⟨by simp [qdown, hx0.le], fun t ht => ?_, fun s t _ _ => ?_⟩
  · right
    show -qdown x t ∈ side V
    unfold qdown
    split_ifs with h1 h2
    · right
      exact ⟨1, t, one_pos, le_rfl, ht, by linarith, by simp, Or.inl rfl⟩
    · rcases eq_or_lt_of_le (show t - x ≤ 1 by linarith) with h3 | h3
      · left; simp [show (1:ℝ) - (t - x) = 0 by linarith]
      · right
        exact ⟨1 - (t - x), x, by linarith, by linarith, hx0.le, hx1.le, by simp, Or.inr hxV⟩
    · left; simp
  · -- 1-Lipschitz on all of ℝ by gluing at x and x+1
    have hA : ∀ s t, (0:ℝ) ≤ s → (0:ℝ) ≤ t → s ≤ x → t ≤ x → ‖qdown x s - qdown x t‖ ≤ |s - t| := by
      intro s t _ _ hs ht
      simp only [qdown]; rw [if_pos hs, if_pos ht]
      rw [neg_sub_neg, norm_sub_rev]; exact exp_lip _ _
    have hB : ∀ s t, x ≤ s → x ≤ t → ‖qdown x s - qdown x t‖ ≤ |s - t| := by
      apply glue _ x (x + 1)
      · intro s t hs' ht' hs ht
        have e1 : qdown x s = -(((1 - (s - x) : ℝ) : ℂ) * exp (x * I)) := by
          unfold qdown; split_ifs with h <;> first | rfl | (exfalso; linarith) | skip
          · have : s = x := le_antisymm h hs'; subst this; simp
        have e2 : qdown x t = -(((1 - (t - x) : ℝ) : ℂ) * exp (x * I)) := by
          unfold qdown; split_ifs with h <;> first | rfl | (exfalso; linarith) | skip
          · have : t = x := le_antisymm h ht'; subst this; simp
        rw [e1, e2]
        have : -(((1 - (s - x) : ℝ) : ℂ) * exp (x * I)) - -(((1 - (t - x) : ℝ) : ℂ) * exp (x * I))
            = ((s - t : ℝ) : ℂ) * exp (x * I) := by push_cast; ring
        rw [this, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
      · intro s t hs ht
        have e : ∀ u, x + 1 ≤ u → qdown x u = 0 := by
          intro u hu
          unfold qdown; split_ifs with h h'
          · linarith
          · have : u = x + 1 := le_antisymm h' hu; subst this; simp
          · rfl
        rw [e s hs, e t ht]; simp
    exact glue _ 0 x hA hB s t (by assumption) (by assumption)

lemma qdown_eq_qbase (x s : ℝ) (hx1 : x < 1) (hs : s ≤ x) : qdown x s = qbase s := by
  unfold qdown qbase
  rw [if_pos hs, min_eq_left (by linarith)]

lemma qdown_hit (x : ℝ) (hx0 : 0 < x) : qdown x (x + 1) = 0 := by
  unfold qdown
  rw [if_neg (by linarith), if_pos le_rfl]; simp

lemma path_cont {X : Set ℂ} {z : ℂ} {p : ℝ → ℂ} (hp : ValidPath X z p) : ContinuousOn p (Ici 0) := by
  have : LipschitzOnWith 1 p (Ici 0) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
    exact hp.2.2 s t hs ht
  exact this.continuousOn

lemma norm_lb {X : Set ℂ} {p : ℝ → ℂ} (hp : ValidPath X 1 p) (s : ℝ) (hs : 0 ≤ s) : 1 - s ≤ ‖p s‖ := by
  have h := hp.2.2 s 0 hs le_rfl
  rw [hp.1, sub_zero, abs_of_nonneg hs] at h
  have := norm_sub_norm_le (1:ℂ) (p s)
  rw [norm_one, norm_sub_rev] at this
  linarith

lemma re_pos_path {U V : Set ℝ} {p : ℝ → ℂ} (hp : ValidPath (Xsp U V) 1 p) (s : ℝ) (hs : 0 ≤ s)
    (hs1 : s < 1) : 0 < (p s).re := by
  by_contra hle; push Not at hle
  have hc : ContinuousOn (fun u => (p u).re) (Icc 0 s) :=
    continuous_re.comp_continuousOn ((path_cont hp).mono Icc_subset_Ici_self)
  obtain ⟨u, hu, hre⟩ := intermediate_value_Icc' hs hc
    (show (0:ℝ) ∈ Icc ((p s).re) ((p 0).re) from ⟨hle, by rw [hp.1]; simp⟩)
  have hu0 : p u ≠ 0 := by
    intro h0
    have := norm_lb hp u hu.1
    rw [h0, norm_zero] at this; linarith [hu.2]
  rcases Xsp_re (hp.2.1 u hu.1) hu0 with ⟨h, _⟩ | h
  · simp only at hre; linarith
  · simp only at hre; linarith

lemma midpoint_eq (a w : ℂ) (hw : ‖w‖ = 1) (ha : ‖a‖ ≤ 1/2) (haw : ‖a - w‖ ≤ 1/2) :
    a = w / 2 := by
  have e : ∀ z : ℂ, ‖z‖^2 = z.re * z.re + z.im * z.im := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have h1 : a.re * a.re + a.im * a.im ≤ 1/4 := by
    rw [← e]; nlinarith [norm_nonneg a]
  have h2 : (a - w).re * (a - w).re + (a - w).im * (a - w).im ≤ 1/4 := by
    rw [← e]; nlinarith [norm_nonneg (a - w)]
  simp only [sub_re, sub_im] at h2
  have h3 : w.re * w.re + w.im * w.im = 1 := by rw [← e, hw]; norm_num
  have hx : a.re = w.re / 2 := by nlinarith [sq_nonneg (a.re - w.re/2), sq_nonneg (a.im - w.im/2)]
  have hy : a.im = w.im / 2 := by nlinarith [sq_nonneg (a.re - w.re/2), sq_nonneg (a.im - w.im/2)]
  apply Complex.ext
  · rw [hx]; simp
  · rw [hy]; simp


/-- The player starting at 1 (spokes at angles U) has no drawing strategy against the player
starting at -1 (spokes at angles V), as soon as no continuous f with f 0 = 0 sends V into U
near 0. -/
theorem player1_no_draw (U V : Set ℝ)
    (hcond : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 (1/2)) → f 0 = 0 →
      (∀ x ∈ Ioc (0:ℝ) (1/2), x ∈ V → f x ∈ U) → False) :
    ¬ ∃ σ, DrawingStrategy (Xsp U V) 1 (-1) σ := by
  rintro ⟨σ, hval, hnl, hdraw⟩
  have hq0 := qbase_valid U V
  have hp := hval qbase hq0
  set p := σ qbase with hpdef
  have hre : ∀ t ∈ Icc (0:ℝ) (1/2), 0 < (p t).re := fun t ht =>
    re_pos_path hp t ht.1 (by linarith [ht.2])
  apply hcond (fun t => arg (p t))
  · intro t ht
    have h1 : ContinuousAt arg (p t) := continuousAt_arg (Or.inl (hre t ht))
    have h2 : ContinuousWithinAt p (Icc 0 (1/2)) t :=
      ((path_cont hp).mono Icc_subset_Ici_self) t ht
    exact h1.comp_continuousWithinAt h2
  · show arg (p 0) = 0
    rw [hp.1, arg_one]
  · intro x hx hxV
    have hx1 : x < 1 := by linarith [hx.2]
    have hqx := qdown_valid U V x hx.1 hx1 hxV
    have hP := hval _ hqx
    set P := σ (qdown x) with hPdef
    have hPx : P x = p x :=
      hnl (qdown x) qbase hqx hq0 x hx.1.le (fun s hs => qdown_eq_qbase x s hx1 hs.2) x
        ⟨hx.1.le, le_rfl⟩
    obtain ⟨s', hs', hPs'⟩ := hdraw (qdown x) hqx (x + 1) (by linarith [hx.1]) (qdown_hit x hx.1)
    replace hPs' : P s' = 0 := hPs'
    have hrex : 0 < (p x).re := hre x ⟨hx.1.le, hx.2⟩
    have hz0 : p x ≠ 0 := fun h => by rw [h] at hrex; simp at hrex
    have hzs : p x ∈ side U := by
      rcases Xsp_re (hp.2.1 x hx.1.le) hz0 with ⟨_, h⟩ | h
      · exact h
      · linarith
    obtain ⟨_, hn1, hnU⟩ := side_struct hzs hz0
    show arg (p x) ∈ U
    by_contra hnot
    have hn : ‖p x‖ = 1 := by
      rcases eq_or_lt_of_le hn1 with h | h
      · exact h
      · exact absurd (hnU h) hnot
    -- P reaches 0 only at time x + 1, along the straight radius
    have hs'1 : 1 ≤ s' := by
      have := norm_lb hP s' hs'.1
      rw [hPs', norm_zero] at this; linarith
    have hs'eq : s' = x + 1 := by
      have := hP.2.2 s' x hs'.1 hx.1.le
      rw [hPs', hPx, zero_sub, norm_neg, hn, abs_of_nonneg (by linarith)] at this
      linarith [hs'.2]
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = x + 1/2 := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := by rw [hm]; linarith [hx.1]
    have ha1 : ‖P m - P x‖ ≤ 1/2 := by
      have := hP.2.2 m x hm0 hx.1.le
      rwa [show m - x = 1/2 by rw [hm]; ring, abs_of_pos (by norm_num)] at this
    have ha2 : ‖P m‖ ≤ 1/2 := by
      have := hP.2.2 m s' hm0 hs'.1
      rw [hPs', sub_zero, hs'eq, show m - (x + 1) = -(1/2) by rw [hm]; ring, abs_neg,
        abs_of_pos (by norm_num)] at this
      exact this
    rw [hPx] at ha1
    have hmid : P m = p x / 2 := midpoint_eq (P m) (p x) hn ha2 ha1
    have hmre : 0 < (P m).re := by rw [hmid]; simp; linarith
    have hm0' : P m ≠ 0 := fun h => by rw [h] at hmre; simp at hmre
    have hms : P m ∈ side U := by
      rcases Xsp_re (hP.2.1 m hm0) hm0' with ⟨_, h⟩ | h
      · exact h
      · linarith
    obtain ⟨_, _, hmU⟩ := side_struct hms hm0'
    have hnm : ‖P m‖ < 1 := by rw [hmid, norm_div, hn]; norm_num
    have := hmU hnm
    rw [hmid, show p x / 2 = p x * ((1/2 : ℝ) : ℂ) by push_cast; ring,
      arg_mul_real (by norm_num : (0:ℝ) < 1/2)] at this
    exact hnot this


lemma valid_neg {U V : Set ℝ} {z : ℂ} {q : ℝ → ℂ} (hq : ValidPath (Xsp V U) z q) :
    ValidPath (Xsp U V) (-z) (fun u => -q u) := by
  refine ⟨by simp [hq.1], fun t ht => Xsp_neg.mpr (hq.2.1 t ht), fun s t hs ht => ?_⟩
  rw [neg_sub_neg, norm_sub_rev]; exact hq.2.2 s t hs ht

/-- The reflection z ↦ -z swaps the two players. -/
lemma swap_strategy {U V : Set ℝ} {σ : (ℝ → ℂ) → (ℝ → ℂ)}
    (hσ : DrawingStrategy (Xsp U V) (-1) 1 σ) :
    DrawingStrategy (Xsp V U) 1 (-1) (fun q s => -(σ (fun u => -q u) s)) := by
  obtain ⟨hval, hnl, hdraw⟩ := hσ
  refine ⟨fun q hq => ?_, fun q q' hq hq' t ht hqq s hs => ?_, fun q hq s hs hqs => ?_⟩
  · have h1 := hval _ (by simpa using valid_neg (U := U) (V := V) hq)
    have h2 := valid_neg (U := V) (V := U) h1
    simpa using h2
  · have := hnl (fun u => -q u) (fun u => -q' u) (by simpa using valid_neg (U := U) (V := V) hq)
      (by simpa using valid_neg (U := U) (V := V) hq') t ht
      (fun u hu => by simp [hqq u hu]) s hs
    simp only [this]
  · obtain ⟨s', hs', h⟩ := hdraw (fun u => -q u) (by simpa using valid_neg (U := U) (V := V) hq) s hs
      (by simp [hqs])
    exact ⟨s', hs', by simp [h]⟩

/-- The explicit angle sets: A = (0,1) \ S and B = (0,1) \ T. -/
def A : Set ℝ := Ioo 0 1 \ S
def B : Set ℝ := Ioo 0 1 \ T

/-- The explicit space: two unit arcs e^{it}, -e^{it} (0 ≤ t ≤ 1) and the radii from the
origin to e^{ia} (a ∈ A) and to -e^{ib} (b ∈ B). -/
def X : Set ℂ := Xsp A B

/-- **Main theorem.** In the race to the origin on X, with one player starting at 1 and the
other at -1, neither player has a drawing strategy. -/
theorem neither_player_draws :
    (¬ ∃ σ, DrawingStrategy X 1 (-1) σ) ∧ (¬ ∃ σ, DrawingStrategy X (-1) 1 σ) := by
  constructor
  · apply player1_no_draw A B
    intro f hf h0 hmap
    exact no_map_B_to_A (1/2) (by norm_num) f hf h0
      (fun x hx hxT => hmap x hx ⟨⟨hx.1, by linarith [hx.2]⟩, hxT⟩)
  · rintro ⟨σ, hσ⟩
    apply player1_no_draw B A _ ⟨_, swap_strategy hσ⟩
    intro f hf h0 hmap
    exact no_map_A_to_B (1/2) (by norm_num) f hf h0
      (fun x hx hxS => hmap x hx ⟨⟨hx.1, by linarith [hx.2]⟩, hxS⟩)


lemma side_eq (U : Set ℝ) : side U =
    {0} ∪ {z | z ≠ 0 ∧ arg z ∈ Icc (0:ℝ) 1 ∧ ‖z‖ ≤ 1 ∧ (‖z‖ = 1 ∨ arg z ∈ U)} := by
  ext z
  constructor
  · intro hz
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      obtain ⟨h1, h2, _⟩ := side_struct hz hz0
      refine ⟨hz0, h1, h2, ?_⟩
      rcases hz with hz | ⟨r, a, hr, _, ha0, ha1, rfl, hU⟩
      · exact absurd hz hz0
      · rw [norm_rexp r a hr.le, arg_rexp r a hr ha0 ha1]; exact hU
  · rintro (hz | ⟨hz0, ha, hn, hU⟩)
    · exact Or.inl hz
    · right
      refine ⟨‖z‖, arg z, norm_pos_iff.mpr hz0, hn, ha.1, ha.2, (norm_mul_exp_arg_mul_I z).symm, hU⟩

lemma measurableSet_side (U : Set ℝ) (hU : MeasurableSet U) : MeasurableSet (side U) := by
  rw [side_eq]
  apply (measurableSet_singleton 0).union
  have h1 : MeasurableSet {z : ℂ | z ≠ 0} := (measurableSet_singleton 0).compl
  have h2 : MeasurableSet {z : ℂ | arg z ∈ Icc (0:ℝ) 1} := measurable_arg measurableSet_Icc
  have h3 : MeasurableSet {z : ℂ | ‖z‖ ≤ 1} := measurable_norm measurableSet_Iic
  have h4 : MeasurableSet {z : ℂ | ‖z‖ = 1} := measurable_norm (measurableSet_singleton 1)
  have h5 : MeasurableSet {z : ℂ | arg z ∈ U} := measurable_arg hU
  exact h1.inter (h2.inter (h3.inter (h4.union h5)))

lemma S_countable : S.Countable :=
  (Set.countable_range ((↑) : ℚ → ℝ)).mono (fun x hx => by
    obtain ⟨q, hq⟩ := S_rat hx; exact ⟨q, hq.symm⟩)

lemma T_countable : T.Countable :=
  (Set.countable_range ((↑) : ℚ → ℝ)).mono (fun x hx => by
    obtain ⟨q, hq⟩ := T_rat hx; exact ⟨q, hq.symm⟩)

/-- The space X is a Borel subset of ℂ. -/
theorem X_measurable : MeasurableSet X := by
  have hA : MeasurableSet A := measurableSet_Ioo.diff S_countable.measurableSet
  have hB : MeasurableSet B := measurableSet_Ioo.diff T_countable.measurableSet
  exact (measurableSet_side A hA).union (measurable_neg (measurableSet_side B hB))

end LionMan
#print axioms LionMan.neither_player_draws
#print axioms LionMan.X_measurable
