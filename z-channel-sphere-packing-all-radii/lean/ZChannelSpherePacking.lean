import Mathlib

open Finset

namespace ZChannel

/-- The weights `w*` of Fazeli–Vardy–Yaakobi, equation (8). -/
noncomputable def wstar (n r : ℕ) (k : ℕ) : ℝ :=
  if hk : k = 0 then 1 else if h : n - r < k then 0 else
    (1 - ∑ i ∈ (Finset.Icc 1 r).attach,
        (((k + r).choose (r - i.1) : ℕ) : ℝ) * wstar n r (k + i.1)) / ((k + r).choose r : ℝ)
termination_by n + 1 - k
decreasing_by
  have := (Finset.mem_Icc.1 i.2); omega

lemma wstar_zero (n r : ℕ) : wstar n r 0 = 1 := by
  rw [wstar]; simp

lemma wstar_top (n r k : ℕ) (hk : n - r < k) : wstar n r k = 0 := by
  rw [wstar]
  have : k ≠ 0 := by omega
  simp [this, hk]

lemma wstar_rec (n r k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n - r) :
    ((k + r).choose r : ℝ) * wstar n r k =
      1 - ∑ i ∈ Finset.Icc 1 r, (((k + r).choose (r - i) : ℕ) : ℝ) * wstar n r (k + i) := by
  rw [wstar]
  have h1 : k ≠ 0 := by omega
  have h2 : ¬ n - r < k := by omega
  simp only [h1, h2, dite_false]
  have hpos : (0 : ℝ) < ((k + r).choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [mul_div_cancel₀ _ hpos.ne']
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 r) (fun i => (((k + r).choose (r - i) : ℕ) : ℝ) * wstar n r (k + i))

lemma sum_Icc_one (r : ℕ) (f : ℕ → ℝ) : ∑ i ∈ Finset.Icc 1 r, f i = ∑ i ∈ Finset.range r, f (i + 1) := by
  rw [show Finset.Icc 1 r = Finset.Ico 1 (r + 1) by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

/-- The key binomial inequality behind the substitution. -/
lemma key_primal (N s i : ℕ) (hi : i < s) :
    ((N + 1).choose (s + 1) : ℝ) * (N.choose (s - (i + 1)) : ℝ) ≤
      (N.choose s : ℝ) * ((N + 1).choose (s - i) : ℝ) := by
  have hA : ((N + 1 : ℕ) : ℝ) * (N.choose s : ℝ) = ((N + 1).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq N s
  have hB : ((N + 1 : ℕ) : ℝ) * (N.choose (s - (i + 1)) : ℝ) =
      ((N + 1).choose (s - i) : ℝ) * ((s - i : ℕ) : ℝ) := by
    have := Nat.add_one_mul_choose_eq N (s - (i + 1))
    rw [show s - (i + 1) + 1 = s - i by omega] at this
    exact_mod_cast this
  have hsi : ((s - i : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have h0 : (0 : ℝ) ≤ (N.choose s : ℝ) * ((N + 1).choose (s - i) : ℝ) := by positivity
  -- multiply the goal by (N+1)(s+1)
  have hs1 : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have : ((N + 1).choose (s + 1) : ℝ) * (N.choose (s - (i + 1)) : ℝ) * (((N + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ))
      ≤ (N.choose s : ℝ) * ((N + 1).choose (s - i) : ℝ) * (((N + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ)) := by
    calc ((N + 1).choose (s + 1) : ℝ) * (N.choose (s - (i + 1)) : ℝ) * (((N + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ))
        = (((N + 1).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ)) *
            (((N + 1 : ℕ) : ℝ) * (N.choose (s - (i + 1)) : ℝ)) := by ring
      _ = (((N + 1 : ℕ) : ℝ) * (N.choose s : ℝ)) * (((N + 1).choose (s - i) : ℝ) * ((s - i : ℕ) : ℝ)) := by
          rw [hA, hB]
      _ ≤ (((N + 1 : ℕ) : ℝ) * (N.choose s : ℝ)) * (((N + 1).choose (s - i) : ℝ) * ((s + 1 : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsi (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right this (by positivity)

theorem wstar_nonneg_pos (n r : ℕ) (hr : 1 ≤ r) : ∀ k, 0 ≤ wstar n r k := by
  intro k
  induction' hm : n + 1 - k using Nat.strong_induction_on with m IH generalizing k
  by_cases hk0 : k = 0
  · subst hk0; rw [wstar_zero]; norm_num
  by_cases htop : n - r < k
  · rw [wstar_top n r k htop]
  have IH' : ∀ j, k < j → 0 ≤ wstar n r j := by
    intro j hj
    by_cases hj2 : n - r < j
    · rw [wstar_top n r j hj2]
    · exact IH (n + 1 - j) (by omega) j rfl
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hrec := wstar_rec n (s + 1) k (by omega) (by omega)
  rw [sum_Icc_one] at hrec
  have hApos : (0 : ℝ) < ((k + (s + 1)).choose (s + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  by_cases hlast : k = n - (s + 1)
  · -- all other weights vanish
    have hz : ∑ i ∈ Finset.range (s + 1), (((k + (s + 1)).choose (s + 1 - (i + 1)) : ℕ) : ℝ) *
        wstar n (s + 1) (k + (i + 1)) = 0 := by
      apply Finset.sum_eq_zero; intro i _; rw [wstar_top n (s + 1) _ (by omega)]; ring
    rw [hz, sub_zero] at hrec
    have := hrec
    nlinarith
  have hrec2 := wstar_rec n (s + 1) (k + 1) (by omega) (by omega)
  rw [sum_Icc_one] at hrec2
  rw [Finset.sum_range_succ'] at hrec
  rw [Finset.sum_range_succ] at hrec2
  set N := k + s + 1 with hN
  have e1 : k + (s + 1) = N := by omega
  have e2 : k + 1 + (s + 1) = N + 1 := by omega
  simp only [e1, e2] at hrec hrec2
  set A := (N.choose (s + 1) : ℝ)
  set B := ((N + 1).choose (s + 1) : ℝ)
  set γ := (N.choose s : ℝ)
  have hB : 0 < B := by simp only [B]; exact_mod_cast Nat.choose_pos (by omega)
  have hBγ : B - γ = A := by
    have := Nat.choose_succ_succ N s
    simp only [A, B, γ]; rw [this]; push_cast; ring
  have hγ0 : (s + 1 - (0 + 1)) = s := by omega
  rw [hγ0, show k + (0 + 1) = k + 1 by omega] at hrec
  -- terms
  set T1 := ∑ i ∈ Finset.range s, ((N.choose (s + 1 - (i + 1 + 1)) : ℕ) : ℝ) * wstar n (s + 1) (k + (i + 1 + 1))
  set T2 := ∑ i ∈ Finset.range s, (((N + 1).choose (s + 1 - (i + 1)) : ℕ) : ℝ) *
      wstar n (s + 1) (k + 1 + (i + 1))
  have hlastterm : 0 ≤ (((N + 1).choose (s + 1 - (s + 1)) : ℕ) : ℝ) * wstar n (s + 1) (k + 1 + (s + 1)) :=
    mul_nonneg (by positivity) (IH' _ (by omega))
  have hcomp : B * T1 ≤ γ * T2 := by
    simp only [T1, T2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    have hw : 0 ≤ wstar n (s + 1) (k + (i + 1 + 1)) := IH' _ (by omega)
    rw [show k + 1 + (i + 1) = k + (i + 1 + 1) by omega, show s + 1 - (i + 1 + 1) = s - (i + 1) by omega,
      show s + 1 - (i + 1) = s - i by omega]
    have := key_primal N s i hi
    calc B * ((N.choose (s - (i + 1)) : ℕ) * wstar n (s + 1) (k + (i + 1 + 1)))
        = (B * (N.choose (s - (i + 1)) : ℝ)) * wstar n (s + 1) (k + (i + 1 + 1)) := by push_cast; ring
      _ ≤ (γ * ((N + 1).choose (s - i) : ℝ)) * wstar n (s + 1) (k + (i + 1 + 1)) :=
          mul_le_mul_of_nonneg_right this hw
      _ = _ := by push_cast; ring
  -- A * B * w_k = (B - γ) + γ * S(k+1) - B * T1  (with S(k+1) = T2 + last)
  have hmain : A * B * wstar n (s + 1) k =
      (B - γ) + γ * (T2 + (((N + 1).choose (s + 1 - (s + 1)) : ℕ) : ℝ) * wstar n (s + 1) (k + 1 + (s + 1)))
        - B * T1 := by
    have h1 : A * wstar n (s + 1) k = 1 - (T1 + γ * wstar n (s + 1) (k + 1)) := by
      rw [hrec]
    have h2 : B * wstar n (s + 1) (k + 1) = 1 -
        (T2 + (((N + 1).choose (s + 1 - (s + 1)) : ℕ) : ℝ) * wstar n (s + 1) (k + 1 + (s + 1))) := by
      rw [hrec2, e2]
    linear_combination B * h1 - γ * h2
  have hpos : 0 ≤ A * B * wstar n (s + 1) k := by
    rw [hmain]; nlinarith [hlastterm, hcomp, hBγ, (show (0:ℝ) ≤ A by positivity)]
  have hAB : 0 < A * B := mul_pos hApos hB
  by_contra hneg
  push Not at hneg
  have : A * B * wstar n (s + 1) k < 0 := mul_neg_of_pos_of_neg hAB hneg
  linarith

/-- The dual solution (Fazeli–Vardy–Yaakobi, Appendix A). -/
noncomputable def ydual (n r : ℕ) (j : ℕ) : ℝ :=
  if hj : j = 0 then 1 else if h : j ≤ n - r then
    ((n.choose j : ℝ) - ∑ k ∈ (Finset.Ico 1 j).attach,
        (((k.1 + r).choose j : ℕ) : ℝ) * ydual n r k.1) / ((j + r).choose j : ℝ)
  else (n.choose j : ℝ) - ∑ k ∈ (Finset.Icc 1 (n - r)).attach,
        (((k.1 + r).choose j : ℕ) : ℝ) * ydual n r k.1
termination_by j
decreasing_by
  · have := (Finset.mem_Ico.1 k.2); omega
  · have := (Finset.mem_Icc.1 k.2); omega

lemma ydual_zero (n r : ℕ) : ydual n r 0 = 1 := by
  rw [ydual]; simp

lemma ydual_low (n r j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ n - r) :
    ((j + r).choose j : ℝ) * ydual n r j =
      (n.choose j : ℝ) - ∑ k ∈ Finset.Ico 1 j, (((k + r).choose j : ℕ) : ℝ) * ydual n r k := by
  rw [ydual]
  have h1 : j ≠ 0 := by omega
  simp only [h1, hj, dite_false, dite_true]
  have hpos : (0 : ℝ) < ((j + r).choose j : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [mul_div_cancel₀ _ hpos.ne']
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 j) (fun k => (((k + r).choose j : ℕ) : ℝ) * ydual n r k)

lemma ydual_high (n r j : ℕ) (hj : n - r < j) :
    ydual n r j = (n.choose j : ℝ) - ∑ k ∈ Finset.Icc 1 (n - r), (((k + r).choose j : ℕ) : ℝ) * ydual n r k := by
  rw [ydual]
  have h1 : j ≠ 0 := by omega
  have h2 : ¬ j ≤ n - r := by omega
  simp only [h1, h2, dite_false]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (n - r)) (fun k => (((k + r).choose j : ℕ) : ℝ) * ydual n r k)

lemma nn_of_mul {a x : ℝ} (ha : 0 < a) (h : 0 ≤ a * x) : 0 ≤ x := by
  by_contra hneg; push Not at hneg
  have := mul_neg_of_pos_of_neg ha hneg; linarith

lemma choose_step (M t : ℕ) :
    ((t + 1 : ℕ) : ℝ) * ((M.choose (t + 1) : ℕ) : ℝ) = ((M - t : ℕ) : ℝ) * (M.choose t : ℝ) := by
  have := Nat.choose_succ_right_eq M t
  have h2 : ((M.choose (t + 1) * (t + 1) : ℕ) : ℝ) = ((M.choose t * (M - t) : ℕ) : ℝ) := by rw [this]
  push_cast at h2 ⊢
  linarith

lemma ydual_nonneg_low (n r : ℕ) : ∀ j, j ≤ n - r → 0 ≤ ydual n r j := by
  intro j
  induction' j using Nat.strong_induction_on with j IH
  intro hj
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · interval_cases j
    · rw [ydual_zero]; norm_num
    · have h := ydual_low n r 1 le_rfl hj
      simp only [Finset.Ico_self, Finset.sum_empty, sub_zero] at h
      have hpos : (0 : ℝ) < ((1 + r).choose 1 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      exact nn_of_mul hpos (by rw [h]; positivity)
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
  have hcj := ydual_low n r (t + 1) (by omega) hj
  have hct := ydual_low n r t (by omega) (by omega)
  rw [show Finset.Ico 1 (t + 1) = insert t (Finset.Ico 1 t) by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)] at hcj
  have hid : ((t + 1 : ℕ) : ℝ) * (((t + r).choose (t + 1) : ℕ) : ℝ) = (r : ℝ) * ((t + r).choose t : ℝ) := by
    rw [choose_step, show t + r - t = r by omega]
  have hn : ((t + 1 : ℕ) : ℝ) * ((n.choose (t + 1) : ℕ) : ℝ) = ((n - t : ℕ) : ℝ) * (n.choose t : ℝ) :=
    choose_step n t
  set S1 := ∑ k ∈ Finset.Ico 1 t, (((k + r).choose (t + 1) : ℕ) : ℝ) * ydual n r k
  set S0 := ∑ k ∈ Finset.Ico 1 t, (((k + r).choose t : ℕ) : ℝ) * ydual n r k
  have hsum : ∑ k ∈ Finset.Ico 1 t, ((r : ℝ) * (((k + r).choose t : ℕ) : ℝ) -
      ((t + 1 : ℕ) : ℝ) * (((k + r).choose (t + 1) : ℕ) : ℝ)) * ydual n r k = (r : ℝ) * S0 - ((t + 1 : ℕ) : ℝ) * S1 := by
    simp only [S0, S1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have e : ((t + 1 : ℕ) : ℝ) * (((t + 1 + r).choose (t + 1) : ℝ) * ydual n r (t + 1)) =
      (((t + 1 : ℕ) : ℝ) * ((n.choose (t + 1) : ℕ) : ℝ) - (r : ℝ) * (n.choose t : ℝ)) +
      ∑ k ∈ Finset.Ico 1 t, ((r : ℝ) * (((k + r).choose t : ℕ) : ℝ) -
        ((t + 1 : ℕ) : ℝ) * (((k + r).choose (t + 1) : ℕ) : ℝ)) * ydual n r k := by
    rw [hsum, hcj]
    linear_combination (-(ydual n r t)) * hid - (r : ℝ) * hct
  have hpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) * ((t + 1 + r).choose (t + 1) : ℝ) := by
    have : 0 < (t + 1 + r).choose (t + 1) := Nat.choose_pos (by omega)
    positivity
  apply nn_of_mul hpos
  rw [mul_assoc, e]
  apply add_nonneg
  · rw [hn]
    have : (r : ℝ) ≤ ((n - t : ℕ) : ℝ) := by exact_mod_cast (by omega)
    nlinarith [(by positivity : (0:ℝ) ≤ (n.choose t : ℝ))]
  · apply Finset.sum_nonneg
    intro k hk
    rw [Finset.mem_Ico] at hk
    apply mul_nonneg _ (IH k (by omega) (by omega))
    rw [choose_step]
    have : ((k + r - t : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega)
    nlinarith [(by positivity : (0:ℝ) ≤ ((k + r).choose t : ℝ))]

lemma choose_ratio (N M p j : ℕ) (hpj : p ≤ j) (hMN : M ≤ N) :
    N.choose p * M.choose j ≤ N.choose j * M.choose p := by
  rcases Nat.lt_or_ge M j with hMj | hMj
  · rw [Nat.choose_eq_zero_of_lt hMj]; simp
  have hpos : 0 < j.choose p := Nat.choose_pos hpj
  have h1 := @Nat.choose_mul N j p hpj
  have h2 := @Nat.choose_mul M j p hpj
  have h3 : (M - p).choose (j - p) ≤ (N - p).choose (j - p) := Nat.choose_le_choose _ (by omega)
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc N.choose p * M.choose j * j.choose p = N.choose p * (M.choose p * (M - p).choose (j - p)) := by
        rw [mul_assoc, h2]
    _ ≤ N.choose p * (M.choose p * (N - p).choose (j - p)) := by gcongr
    _ = (N.choose p * (N - p).choose (j - p)) * M.choose p := by ring
    _ = N.choose j * M.choose p * j.choose p := by rw [← h1]; ring

lemma ydual_nonneg (n r : ℕ) (j : ℕ) : 0 ≤ ydual n r j := by
  rcases le_or_gt j (n - r) with hj | hj
  · exact ydual_nonneg_low n r j hj
  rw [ydual_high n r j hj]
  rcases Nat.eq_zero_or_pos (n - r) with hp | hp
  · rw [hp]; simp
  set p := n - r with hpdef
  have hpr : p + r = n := by omega
  have hcp := ydual_low n r p hp le_rfl
  rw [hpr] at hcp
  rw [show Finset.Icc 1 p = insert p (Finset.Ico 1 p) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), hpr]
  have hCp : (0 : ℝ) < (n.choose p : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  apply nn_of_mul hCp
  have e : (n.choose p : ℝ) * ((n.choose j : ℝ) - ((((n.choose j : ℕ) : ℝ) * ydual n r p) +
      ∑ k ∈ Finset.Ico 1 p, (((k + r).choose j : ℕ) : ℝ) * ydual n r k)) =
      ∑ k ∈ Finset.Ico 1 p, ((n.choose j : ℝ) * (((k + r).choose p : ℕ) : ℝ) -
        (n.choose p : ℝ) * (((k + r).choose j : ℕ) : ℝ)) * ydual n r k := by
    have hs : ∑ k ∈ Finset.Ico 1 p, ((n.choose j : ℝ) * (((k + r).choose p : ℕ) : ℝ) -
        (n.choose p : ℝ) * (((k + r).choose j : ℕ) : ℝ)) * ydual n r k =
        (n.choose j : ℝ) * ∑ k ∈ Finset.Ico 1 p, (((k + r).choose p : ℕ) : ℝ) * ydual n r k -
        (n.choose p : ℝ) * ∑ k ∈ Finset.Ico 1 p, (((k + r).choose j : ℕ) : ℝ) * ydual n r k := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hs]
    linear_combination (-(n.choose j : ℝ)) * hcp
  rw [e]
  apply Finset.sum_nonneg
  intro k hk
  rw [Finset.mem_Ico] at hk
  apply mul_nonneg _ (ydual_nonneg_low n r k (by omega))
  have := choose_ratio n (k + r) p j (by omega) (by omega)
  have : ((n.choose p * (k + r).choose j : ℕ) : ℝ) ≤ ((n.choose j * (k + r).choose p : ℕ) : ℝ) := by
    exact_mod_cast this
  push_cast at this
  linarith

theorem wstar_nonneg (n r k : ℕ) : 0 ≤ wstar n r k := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    by_cases hk0 : k = 0
    · subst hk0; rw [wstar_zero]; norm_num
    by_cases htop : n - 0 < k
    · rw [wstar_top n 0 k htop]
    have h := wstar_rec n 0 k (by omega) (by omega)
    simp at h; rw [h]; norm_num
  · exact wstar_nonneg_pos n r hr k

/-- The averaged (reduced) covering constraint for weight `ℓ`, as in LP (7). -/
noncomputable def g (n r ℓ : ℕ) (W : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (if ℓ ≤ j + r then (ℓ.choose j : ℝ) else 0) * W j

lemma g_reindex (n r k : ℕ) (hk : k + r ≤ n) (W : ℕ → ℝ) :
    g n r (k + r) W = ∑ i ∈ Finset.range (r + 1), (((k + r).choose (r - i) : ℕ) : ℝ) * W (k + i) := by
  unfold g
  rw [show n + 1 = k + ((r + 1) + (n - k - r)) by omega, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range k, (if k + r ≤ x + r then (((k + r).choose x : ℕ) : ℝ) else 0) * W x = 0 := by
    apply Finset.sum_eq_zero; intro x hx; rw [Finset.mem_range] at hx; rw [if_neg (by omega)]; ring
  have h3 : ∑ x ∈ Finset.range (n - k - r), (if k + r ≤ k + (r + 1 + x) + r then
      (((k + r).choose (k + (r + 1 + x)) : ℕ) : ℝ) else 0) * W (k + (r + 1 + x)) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [h1, h3, zero_add, add_zero]
  apply Finset.sum_congr rfl
  intro i hi; rw [Finset.mem_range] at hi
  rw [if_pos (by omega), Nat.choose_symm_of_eq_add (show k + r = (k + i) + (r - i) by omega)]

lemma g_zero (n r : ℕ) (W : ℕ → ℝ) : g n r 0 W = W 0 := by
  unfold g
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · simp

lemma g_wstar_eq (n r k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n - r) : g n r (k + r) (wstar n r) = 1 := by
  rw [g_reindex n r k (by omega), Finset.sum_range_succ']
  have := wstar_rec n r k hk1 hk
  rw [sum_Icc_one] at this
  simp only [Nat.sub_zero, add_zero]
  linarith

lemma g_wstar_ge (n r ℓ : ℕ) (hℓ : ℓ ≤ n) : 1 ≤ g n r ℓ (wstar n r) := by
  rcases le_or_gt ℓ r with h | h
  · unfold g
    have := Finset.single_le_sum (f := fun j => (if ℓ ≤ j + r then (ℓ.choose j : ℝ) else 0) * wstar n r j)
      (s := Finset.range (n + 1)) (fun j _ => by
        split_ifs
        · exact mul_nonneg (by positivity) (wstar_nonneg n r j)
        · simp) (a := 0) (by simp)
    simp only [Nat.choose_zero_right, wstar_zero] at this
    rw [if_pos (by omega)] at this
    simpa using this
  · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + r := ⟨ℓ - r, by omega⟩
    rw [g_wstar_eq n r k (by omega) (by omega)]

/-- The column sums of the dual: they equal the objective coefficients `C(n, j)`. -/
lemma col_eq (n r j : ℕ) (hj : j ≤ n) :
    ((Nat.choose 0 j : ℕ) : ℝ) * ydual n r 0 +
      ∑ k ∈ Finset.Icc 1 (n - r), ydual n r k * (if k + r ≤ j + r then (((k + r).choose j : ℕ) : ℝ) else 0) +
      (if n - r < j then ydual n r j else 0) = (n.choose j : ℝ) := by
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    rw [Finset.sum_eq_zero (fun k hk => by rw [Finset.mem_Icc] at hk; rw [if_neg (by omega)]; ring)]
    simp [ydual_zero]
  rw [Nat.choose_eq_zero_of_lt hpos]
  rcases le_or_gt j (n - r) with hjp | hjp
  · rw [if_neg (by omega)]
    have := ydual_low n r j hpos hjp
    have hs : ∑ k ∈ Finset.Icc 1 (n - r), ydual n r k * (if k + r ≤ j + r then (((k + r).choose j : ℕ) : ℝ) else 0)
        = ∑ k ∈ Finset.Ico 1 j, (((k + r).choose j : ℕ) : ℝ) * ydual n r k + ((j + r).choose j : ℝ) * ydual n r j := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n - r)) (fun k => k ≤ j)]
      rw [Finset.sum_eq_zero (s := Finset.filter (fun k => ¬ k ≤ j) _)
        (fun k hk => by rw [Finset.mem_filter] at hk; rw [if_neg (by omega)]; ring), add_zero]
      rw [show Finset.filter (fun k => k ≤ j) (Finset.Icc 1 (n - r)) = insert j (Finset.Ico 1 j) by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), if_pos le_rfl, add_comm]
      congr 1
      · apply Finset.sum_congr rfl; intro k hk; rw [Finset.mem_Ico] at hk; rw [if_pos (by omega)]; ring
      · push_cast; ring
    rw [hs]; push_cast at this ⊢; linarith
  · rw [if_pos hjp, ydual_high n r j hjp]
    have : ∑ k ∈ Finset.Icc 1 (n - r), ydual n r k * (if k + r ≤ j + r then (((k + r).choose j : ℕ) : ℝ) else 0)
        = ∑ k ∈ Finset.Icc 1 (n - r), (((k + r).choose j : ℕ) : ℝ) * ydual n r k := by
      apply Finset.sum_congr rfl; intro k hk; rw [Finset.mem_Icc] at hk; rw [if_pos (by omega)]; ring
    rw [this]; push_cast; ring

/-- The weak-duality decomposition of the objective of LP (7). -/
lemma decomp (n r : ℕ) (W : ℕ → ℝ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * W j =
      ydual n r 0 * g n r 0 W + ∑ k ∈ Finset.Icc 1 (n - r), ydual n r k * g n r (k + r) W +
      ∑ j ∈ Finset.range (n + 1), (if n - r < j then ydual n r j else 0) * W j := by
  have hcol : ∀ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * W j =
      (((Nat.choose 0 j : ℕ) : ℝ) * ydual n r 0) * W j +
      ∑ k ∈ Finset.Icc 1 (n - r), ydual n r k * ((if k + r ≤ j + r then (((k + r).choose j : ℕ) : ℝ) else 0) * W j) +
      (if n - r < j then ydual n r j else 0) * W j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← col_eq n r j (by omega)]
    simp only [Finset.sum_mul, add_mul]
    congr 1; congr 1
    apply Finset.sum_congr rfl; intro k _; ring
  rw [Finset.sum_congr rfl hcol, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  unfold g
  congr 1; congr 1
  · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
    by_cases h : j = 0
    · subst h; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · apply Finset.sum_congr rfl; intro k _; rw [Finset.mul_sum]

/-- Optimality of `w*` in the reduced LP (7). -/
theorem reduced_optimal (n r : ℕ) (W : ℕ → ℝ) (hW : ∀ j ≤ n, 0 ≤ W j)
    (hc : ∀ ℓ ≤ n, 1 ≤ g n r ℓ W) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * wstar n r j ≤
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * W j := by
  rw [decomp n r W, decomp n r (wstar n r), g_zero, g_zero, wstar_zero]
  have h1 : ∑ k ∈ Finset.Icc 1 (n - r), ydual n r k * g n r (k + r) (wstar n r) ≤
      ∑ k ∈ Finset.Icc 1 (n - r), ydual n r k * g n r (k + r) W := by
    apply Finset.sum_le_sum; intro k hk; rw [Finset.mem_Icc] at hk
    rw [g_wstar_eq n r k hk.1 hk.2]
    exact mul_le_mul_of_nonneg_left (hc _ (by omega)) (ydual_nonneg n r k)
  have h2 : ∑ j ∈ Finset.range (n + 1), (if n - r < j then ydual n r j else 0) * wstar n r j ≤
      ∑ j ∈ Finset.range (n + 1), (if n - r < j then ydual n r j else 0) * W j := by
    apply Finset.sum_le_sum; intro j hj; rw [Finset.mem_range] at hj
    split_ifs with h
    · rw [wstar_top n r j h, mul_zero]; exact mul_nonneg (ydual_nonneg n r j) (hW j (by omega))
    · simp
  have h0 : ydual n r 0 * 1 ≤ ydual n r 0 * W 0 := by
    have := hc 0 (by omega); rw [g_zero] at this
    exact mul_le_mul_of_nonneg_left this (ydual_nonneg n r 0)
  linarith

/-! ### The full LP over all words of length `n` -/

/-- Words of length `n` are subsets of `Fin n` (the positions of the ones). The Z-channel ball of
radius `r` around `x`: words `y ≤ x` obtained by turning at most `r` ones of `x` into zeros. -/
def ball {n : ℕ} (r : ℕ) (x : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  x.powerset.filter (fun y => x.card ≤ y.card + r)

/-- Fractional transversals of the hypergraph of Z-channel balls (feasible points of LP (3)). -/
def IsFracTransversal {n : ℕ} (r : ℕ) (w : Finset (Fin n) → ℝ) : Prop :=
  (∀ y, 0 ≤ w y) ∧ ∀ x, 1 ≤ ∑ y ∈ ball r x, w y

lemma sum_card (n : ℕ) (f : ℕ → ℝ) :
    ∑ x : Finset (Fin n), f x.card = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * f j := by
  have := Finset.sum_powerset_apply_card (f := f) (x := (Finset.univ : Finset (Fin n)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
  rw [this]; simp [nsmul_eq_mul]

lemma ball_sum_card {n : ℕ} (r : ℕ) (x : Finset (Fin n)) (f : ℕ → ℝ) :
    ∑ y ∈ ball r x, f y.card = g n r x.card f := by
  unfold ball g
  rw [Finset.sum_filter]
  have := Finset.sum_powerset_apply_card (f := fun j => if x.card ≤ j + r then f j else 0) (x := x)
  rw [this]
  have hx : x.card ≤ n := by simpa using Finset.card_le_univ x
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : x.card + 1 ≤ n + 1)]
  rw [Finset.sum_eq_zero (s := Finset.Ico (x.card + 1) (n + 1)) (fun i hi => by
    rw [Finset.mem_Ico] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp), add_zero]
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> simp [nsmul_eq_mul]

lemma count_supersets {n : ℕ} (y : Finset (Fin n)) (ℓ : ℕ) (hy : y.card ≤ ℓ) :
    (Finset.univ.filter (fun x : Finset (Fin n) => x.card = ℓ ∧ y ⊆ x)).card =
      (n - y.card).choose (ℓ - y.card) := by
  have h : (Finset.univ.filter (fun x : Finset (Fin n) => x.card = ℓ ∧ y ⊆ x)).card =
      (Finset.powersetCard (ℓ - y.card) (Finset.univ \ y)).card := by
    apply Finset.card_nbij' (fun x => x \ y) (fun u => u ∪ y)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hx.2, hx.1]
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, Finset.subset_union_right⟩
      have hd : Disjoint u y := by
        rw [Finset.disjoint_left]; intro a ha hay
        have := hu.1 ha; simp at this; exact this hay
      rw [Finset.card_union_of_disjoint hd, hu.2]; omega
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.sdiff_union_of_subset hx.2
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hu
      ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd h1 h2
      · intro ha; refine ⟨Or.inl ha, ?_⟩
        have := hu.1 ha; simp at this; exact this
  rw [h, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- Averaging a fractional transversal over each weight class gives a feasible point of LP (7)
with the same objective value. -/
lemma average {n r : ℕ} (w : Finset (Fin n) → ℝ) (hw : IsFracTransversal r w) :
    ∃ W : ℕ → ℝ, (∀ j ≤ n, 0 ≤ W j) ∧ (∀ ℓ ≤ n, 1 ≤ g n r ℓ W) ∧
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * W j = ∑ x, w x := by
  set S : ℕ → ℝ := fun j => ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin n) => y.card = j), w y with hS
  have hfib : ∀ c : ℕ → ℝ, ∑ y, c y.card * w y = ∑ j ∈ Finset.range (n + 1), c j * S j := by
    intro c
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : Finset (Fin n) => y.card) (t := Finset.range (n + 1))
      (fun y _ => by simpa [Nat.lt_succ_iff] using Finset.card_le_univ y)]
    apply Finset.sum_congr rfl; intro j _
    simp only [hS, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y hy
    simp only [Finset.mem_filter] at hy; rw [hy.2]
  have hCpos : ∀ j ≤ n, (0 : ℝ) < (n.choose j : ℝ) := fun j hj => by exact_mod_cast Nat.choose_pos hj
  refine ⟨fun j => S j / (n.choose j : ℝ), ?_, ?_, ?_⟩
  · intro j hj
    exact div_nonneg (Finset.sum_nonneg (fun y _ => hw.1 y)) (hCpos j hj).le
  · intro ℓ hℓ
    -- sum the covering constraints over all words of weight ℓ
    have hcount : ((Finset.univ.filter (fun x : Finset (Fin n) => x.card = ℓ)).card : ℝ) = (n.choose ℓ : ℝ) := by
      have : Finset.univ.filter (fun x : Finset (Fin n) => x.card = ℓ) =
          Finset.powersetCard ℓ (Finset.univ : Finset (Fin n)) := by
        ext x; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsum1 : (n.choose ℓ : ℝ) ≤ ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => x.card = ℓ),
        ∑ y ∈ ball r x, w y := by
      have := Finset.card_nsmul_le_sum (Finset.univ.filter (fun x : Finset (Fin n) => x.card = ℓ))
        (fun x => ∑ y ∈ ball r x, w y) 1 (fun x _ => hw.2 x)
      rw [nsmul_eq_mul, mul_one, hcount] at this
      exact this
    have hswap : ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => x.card = ℓ), ∑ y ∈ ball r x, w y =
        ∑ y, (if y.card ≤ ℓ ∧ ℓ ≤ y.card + r then ((n - y.card).choose (ℓ - y.card) : ℝ) else 0) * w y := by
      have e1 : ∀ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => x.card = ℓ), ∑ y ∈ ball r x, w y =
          ∑ y, (if y ⊆ x ∧ ℓ ≤ y.card + r then w y else 0) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        unfold ball
        rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ x.powerset)]
        · apply Finset.sum_congr rfl; intro y hy
          rw [Finset.mem_powerset] at hy; rw [hx]; simp [hy]
        · intro y _ hy
          rw [Finset.mem_powerset] at hy; simp [hy]
      rw [Finset.sum_congr rfl e1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [← Finset.sum_filter]
      split_ifs with hc
      · rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
        rw [← count_supersets y ℓ hc.1]
        congr 2
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2, hc.2⟩
      · rw [zero_mul]
        apply Finset.sum_eq_zero
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exfalso; apply hc
        exact ⟨hx.1 ▸ Finset.card_le_card hx.2.1, hx.2.2⟩
    have hgW : ∑ y, (if y.card ≤ ℓ ∧ ℓ ≤ y.card + r then ((n - y.card).choose (ℓ - y.card) : ℝ) else 0) * w y =
        (n.choose ℓ : ℝ) * g n r ℓ (fun j => S j / (n.choose j : ℝ)) := by
      rw [hfib (fun j => if j ≤ ℓ ∧ ℓ ≤ j + r then ((n - j).choose (ℓ - j) : ℝ) else 0)]
      unfold g
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      rw [Finset.mem_range] at hj
      by_cases hjl : j ≤ ℓ
      · by_cases hr : ℓ ≤ j + r
        · rw [if_pos ⟨hjl, hr⟩, if_pos hr]
          have hid := @Nat.choose_mul n ℓ j hjl
          have hid' : (n.choose ℓ : ℝ) * (ℓ.choose j : ℝ) = (n.choose j : ℝ) * ((n - j).choose (ℓ - j) : ℝ) := by
            exact_mod_cast hid
          field_simp [(hCpos j (by omega)).ne']
          linear_combination (-S j) * hid'
        · rw [if_neg (by omega), if_neg hr]; ring
      · rw [if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega : ℓ < j)]; simp
    rw [hswap, hgW] at hsum1
    have := hCpos ℓ hℓ
    nlinarith
  · have h1 := hfib (fun _ => (1 : ℝ))
    simp only [one_mul] at h1
    rw [h1]
    apply Finset.sum_congr rfl; intro j hj
    rw [Finset.mem_range] at hj
    field_simp [(hCpos j (by omega)).ne']

/-- **Main theorem.** For every length `n` and radius `r`, the weights `w*` of Fazeli–Vardy–Yaakobi
(constant on weight classes) form an optimal fractional transversal of the hypergraph of
Z-channel balls; its value `τ*` is `∑ C(n,j) w*_j`. -/
theorem fvy_conjecture (n r : ℕ) :
    IsFracTransversal r (fun x : Finset (Fin n) => wstar n r x.card) ∧
    (∀ w : Finset (Fin n) → ℝ, IsFracTransversal r w →
      ∑ x : Finset (Fin n), wstar n r x.card ≤ ∑ x, w x) ∧
    ∑ x : Finset (Fin n), wstar n r x.card =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * wstar n r j := by
  refine ⟨⟨fun y => wstar_nonneg n r _, fun x => ?_⟩, fun w hw => ?_, sum_card n (wstar n r)⟩
  · rw [ball_sum_card r x (wstar n r)]
    exact g_wstar_ge n r x.card (by simpa using Finset.card_le_univ x)
  · obtain ⟨W, h0, h1, h2⟩ := average w hw
    rw [sum_card n (wstar n r), ← h2]
    exact reduced_optimal n r W h0 h1

end ZChannel

#print axioms ZChannel.fvy_conjecture
