import KnuthDiam.Arith
set_option linter.unusedSectionVars false

/-!
# Lower bound for the diameter of Knuth's leaper graph on the `(r+s) × 2s` board

For `r < s` with `gcd(r + s, 2r) = 1` (Knuth's connectivity condition) write `T = |t|`, where
`t ≡ s - r (mod 2r)`, `-r < t ≤ r`.  The cells `P = (0, 2s-1)` and `Q = (0, (s+r-1) mod 2r)`
satisfy: every walk from `P` to `Q` has length `M` with `r M + 2r² + 2r ≥ (2r + T) s`.
-/

namespace KD

variable {r s : ℕ}

/-- `P = (0, 2s - 1)`. -/
def P (hrs : r < s) : V r s := (⟨0, by omega⟩, ⟨2 * s - 1, by omega⟩)
/-- `Q = (0, (s + r - 1) mod 2r)`. -/
def Q (hr : 1 ≤ r) (hrs : r < s) : V r s :=
  (⟨0, by omega⟩, ⟨yQ r s, by unfold yQ; have := Nat.mod_lt (s + r - 1) (show 0 < 2 * r by omega); omega⟩)

lemma di_split {u v : V r s} : di u v = dL u v + dG u v := by
  unfold dL dG; split_ifs <;> simp

section
variable (hr : 1 ≤ r) (hrs : r < s) (hcop : Nat.Coprime (r + s) (2 * r))
include hr hrs hcop

theorem walk_lower_bound (p : (G r s hr).Walk (P hrs) (Q hr hrs)) :
    (2 * r + T r s) * s ≤ r * p.length + 2 * r ^ 2 + 2 * r := by
  -- arithmetic consequences of the coprimality hypothesis
  have hcs : Nat.Coprime s r := by
    have h1 : Nat.Coprime (r + s) r := Nat.Coprime.coprime_dvd_right (Dvd.intro_left 2 rfl) hcop
    rw [add_comm] at h1
    exact Nat.coprime_add_self_left.mp h1
  have hodd : (r + s) % 2 = 1 := by
    have h1 : Nat.Coprime (r + s) 2 := Nat.Coprime.coprime_dvd_right (Dvd.intro r rfl) hcop
    exact Nat.odd_iff.mp ((Nat.coprime_two_right).mp h1)
  have hicop : IsCoprime ((s : ℤ) - r) (2 * r) := by
    have h1 := Nat.isCoprime_iff_coprime.mpr hcop
    push_cast at h1
    have := h1.add_mul_left_left (-1)
    convert this using 1; ring
  -- the walk sums
  set K := wsum kap p
  set H := wsum eta p
  set SL := wsum dL p
  set SG := wsum dG p
  set E := wsum (eps r s) p
  have hXP : X (P hrs) = 0 := rfl
  have hXQ : X (Q hr hrs) = 0 := rfl
  have hYP : Y (P hrs) = 2 * s - 1 := rfl
  have hYQ : Y (Q hr hrs) = yQ r s := rfl
  -- height
  have hY : ((yQ r s : ℕ) : ℤ) - ((2 * s - 1 : ℕ) : ℤ) = s * K + r * H := by
    rw [← hYP, ← hYQ]
    have := wsum_tele (fun a b => ((Y b : ℤ) - Y a)) (fun a => (Y a : ℤ)) (fun _ _ _ => rfl) p
    rw [← this, wsum_congr (fun a b h => step_y hr hrs h) p, wsum_add, wsum_zsmul, wsum_zsmul]
  -- columns
  have hX : (r : ℤ) * SL = s * SG := by
    have := wsum_tele (fun a b => ((X b : ℤ) - X a)) (fun a => (X a : ℤ)) (fun _ _ _ => rfl) p
    rw [wsum_congr (fun a b h => step_x hr hrs h) p, wsum_sub, wsum_zsmul, wsum_zsmul,
      hXP, hXQ] at this
    linarith
  -- the invariant psi
  have hpsi : (2 * r : ℤ) ∣ (((yQ r s : ℕ) : ℤ) - ((2 * s - 1 : ℕ) : ℤ)) + r * (SL + SG) - ((s : ℤ) - r) * K := by
    have := wsum_dvd _ _ (fun a b h => step_psi hr hrs h) p
    have e : wsum (fun a b => ((Y b : ℤ) - Y a) + r * di a b - ((s : ℤ) - r) * kap a b) p
        = (((yQ r s : ℕ) : ℤ) - ((2 * s - 1 : ℕ) : ℤ)) + r * (SL + SG) - ((s : ℤ) - r) * K := by
      rw [wsum_sub, wsum_add, wsum_zsmul, wsum_zsmul,
        wsum_tele (fun a b => ((Y b : ℤ) - Y a)) (fun a => (Y a : ℤ)) (fun _ _ _ => rfl) p,
        wsum_congr (fun a b _ => (di_split (u := a) (v := b))) p, wsum_add, hYP, hYQ]
    rwa [e] at this
  -- parity
  have hpar : (2 : ℤ) ∣ K - SL := by
    have := wsum_dvd _ _ (fun a b h => step_par hr hrs h) p
    rwa [wsum_sub] at this
  -- odd-gap potential
  have hTheta : wsum (theta r s) p = (AA r s : ℚ) * K := by
    rw [wsum_congr (fun a b h => theta_step hr hrs h) p, wsum_add, wsum_smul, wsum_cast,
      wsum_tele (fun a b => Phi r s b - Phi r s a) (Phi r s) (fun _ _ _ => rfl) p,
      Phi_end hr hrs _ (Or.inl (by rw [hXQ]; omega)), Phi_end hr hrs _ (Or.inl (by rw [hXP]; omega))]
    ring
  have hbound : ∀ σ : ℚ, (σ = 1 ∨ σ = -1) →
      |(AA r s : ℚ) * K + σ * E| + |(H : ℚ)| ≤ p.length := by
    intro σ hσ
    have := wsum_abs_le _ _ (fun a b h => step_bound hr hrs σ hσ h) p
    rwa [wsum_add, wsum_smul, wsum_cast, wsum_cast, hTheta] at this
  have hLG : |(SL : ℚ)| + |(SG : ℚ)| ≤ p.length := by
    have := wsum_abs_le _ _ (fun a b h => step_LG hr hrs h) p
    rwa [wsum_cast, wsum_cast] at this
  -- flow conservation
  have hJ : ∀ ρ, J r s ρ (Q hr hrs) = J r s ρ (P hrs) := fun ρ => rfl
  have hJ' : ∀ ρ, J' r s ρ (Q hr hrs) = J' r s ρ (P hrs) := fun ρ => rfl
  have hSH : ∀ ρ, wsum (Sr r s ρ) p = aa r s ρ * wsum (gH r s ρ) p := by
    intro ρ
    rw [wsum_congr (fun a b h => Sr_step_H hr hrs ρ h) p, wsum_add, wsum_zsmul,
      wsum_tele (fun a b => J r s ρ b - J r s ρ a) (J r s ρ) (fun _ _ _ => rfl) p, hJ]
    ring
  have hSL : ∀ ρ, wsum (Sr r s ρ) p = aa r s ρ * wsum (gL r s ρ) p := by
    intro ρ
    rw [wsum_congr (fun a b h => Sr_step_L hr hrs ρ h) p, wsum_add, wsum_zsmul,
      wsum_tele (fun a b => J' r s ρ b - J' r s ρ a) (J' r s ρ) (fun _ _ _ => rfl) p, hJ']
    ring
  set Gf : ℕ → ℤ := fun ρ => wsum (gH r s ρ) p with hGf
  have hHL : ∀ ρ < r, wsum (gL r s ρ) p = Gf ρ := by
    intro ρ hρ
    have h1 := hSH ρ; rw [hSL ρ] at h1
    have hpos : (aa r s ρ : ℤ) ≠ 0 := by have := aa_pos hr hrs hρ; omega
    exact mul_left_cancel₀ hpos h1
  have hff : ∀ c < r, Gf (ff r s c) = Gf c := by
    intro c hc
    rw [← hHL _ (ff_lt hr hrs hc)]
    exact wsum_congr (fun a b h => gL_ff hr hrs hc h) p
  set w := Gf 0
  have hconst := const_of_ff hr hrs hcs Gf hff
  have hSG : SG = r * w := by
    change wsum dG p = _
    rw [wsum_congr (fun a b h => dG_sum hr hrs h) p, wsum_finset_sum,
      Finset.sum_congr rfl (fun ρ hρ => hconst ρ (Finset.mem_range.1 hρ))]
    simp [w]
  set Ev := (Finset.range r).filter (fun ρ => aa r s ρ % 2 = 0)
  have hE : E = w * ∑ ρ ∈ Ev, (aa r s ρ : ℤ) := by
    change wsum (eps r s) p = _
    rw [wsum_congr (fun a b h => eps_sum hr hrs h) p, wsum_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ρ hρ => ?_)
    have hρ' : ρ < r := Finset.mem_range.1 (Finset.mem_filter.1 hρ).1
    rw [hSH ρ]
    change (aa r s ρ : ℤ) * Gf ρ = _
    rw [hconst ρ hρ']; ring
  have hSLw : SL = s * w := by
    have : (r : ℤ) * SL = r * (s * w) := by rw [hX, hSG]; ring
    exact mul_left_cancel₀ (by exact_mod_cast (show r ≠ 0 by omega)) this
  have hEv : (T r s : ℤ) * AA r s ≤ ∑ ρ ∈ Ev, (aa r s ρ : ℤ) := by
    have h1 : Ev.card • (AA r s : ℤ) ≤ ∑ ρ ∈ Ev, (aa r s ρ : ℤ) :=
      Finset.card_nsmul_le_sum _ _ _ (fun ρ hρ => by
        exact_mod_cast AA_le_aa hr hrs (Finset.mem_range.1 (Finset.mem_filter.1 hρ).1))
    have h2 : (T r s : ℤ) ≤ Ev.card := by exact_mod_cast even_card hr hrs
    rw [nsmul_eq_mul] at h1
    have : (0 : ℤ) ≤ AA r s := by positivity
    nlinarith
  -- congruences
  set D : ℤ := 2 * s - 1 - yQ r s with hD
  have hyQ := Nat.mod_add_div (s + r - 1) (2 * r)
  have hyQlt : yQ r s < 2 * r := Nat.mod_lt _ (by omega)
  set n0 := (s + r - 1) / (2 * r)
  have hDn : D = (s - r : ℤ) + 2 * r * n0 := by
    have : (yQ r s : ℤ) + 2 * r * n0 = s + r - 1 := by
      have h : yQ r s + 2 * r * n0 = s + r - 1 := hyQ
      have : ((yQ r s + 2 * r * n0 : ℕ) : ℤ) = ((s + r - 1 : ℕ) : ℤ) := by rw [h]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this
      push_cast at this; linarith
    rw [hD]; linarith
  have hYD : ((yQ r s : ℕ) : ℤ) - ((2 * s - 1 : ℕ) : ℤ) = -D := by
    rw [hD]; push_cast [show 1 ≤ 2 * s by omega]; ring
  rw [hYD] at hY hpsi
  rw [hSLw, hSG, hDn] at hpsi
  rw [hSLw] at hpar
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (r : ℤ) + s = 2 * a + 1 := ⟨(r + s : ℕ) / 2, by
    have := Nat.mod_add_div (r + s) 2; rw [hodd] at this; push_cast; omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (s : ℤ) - r = 2 * b + 1 := ⟨a - r, by linarith⟩
  obtain ⟨c, hc⟩ := hpsi
  obtain ⟨i, hi⟩ := hpar
  have hw : w % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one w with h0 | h1
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j, w = 2 * j := ⟨w / 2, by omega⟩
      have hK : K = 2 * (s * j + i) := by rw [hj] at hi; linarith
      have : -(2 * b + 1) - 2 * r * n0 + r * (s * (2 * j) + r * (2 * j)) - (2 * b + 1) * (2 * (s * j + i))
          = 2 * r * c := by rw [← hb, ← hj, ← hK]; linarith
      ring_nf at this
      omega
    · exact h1
  obtain ⟨j, hj⟩ : ∃ j, w = 2 * j + 1 := ⟨w / 2, by omega⟩
  have hK : (2 * r : ℤ) ∣ K + 1 - r := by
    have hdv : (2 * r : ℤ) ∣ ((s : ℤ) - r) * (K + 1 - r) :=
      ⟨-n0 + 2 * a * j + a + j - b - c, by
        rw [hb]
        have e1 : (r : ℤ) * (s * w + r * w) = r * (2 * a + 1) * (2 * j + 1) := by
          rw [← ha, hj]; ring
        rw [hb] at hc
        linear_combination (-1 : ℤ) * hc + e1⟩
    exact hicop.symm.dvd_of_dvd_mul_left hdv
  -- final inequality
  have hrA := rAA hr hrs
  have hTb := T_bounds hr hrs (by omega)
  have key := final_arith r s (T r s) (AA r s) p.length K H w (∑ ρ ∈ Ev, (aa r s ρ : ℤ)) D
    (by exact_mod_cast hr) (by exact_mod_cast hrs) (by exact_mod_cast hTb.1)
    (by exact_mod_cast hTb.2)
    (by have := hrA.1; zify [hrs.le] at this; linarith) (by positivity)
    (by rw [hD]; push_cast; omega) (by rw [hD]; push_cast; omega) hY hK hw
    (by
      have h := hLG
      rw [hSLw, hSG] at h
      push_cast at h
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℚ) ≤ s),
        abs_of_nonneg (by positivity : (0:ℚ) ≤ r)] at h
      have : ((s + r : ℤ) : ℚ) * |(w : ℚ)| ≤ p.length := by push_cast; linarith
      exact_mod_cast this)
    hEv
    (by
      have h := hbound 1 (Or.inl rfl)
      rw [hE, one_mul] at h
      exact_mod_cast h)
    (by
      have h := hbound (-1) (Or.inr rfl)
      rw [hE, neg_one_mul, ← sub_eq_add_neg] at h
      exact_mod_cast h)
  exact_mod_cast key

/-- The same bound for the graph distance. -/
theorem dist_lower_bound (hreach : (G r s hr).Reachable (P hrs) (Q hr hrs)) :
    (2 * r + T r s) * s ≤ r * (G r s hr).dist (P hrs) (Q hr hrs) + 2 * r ^ 2 + 2 * r := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rw [← hp]; exact walk_lower_bound hr hrs hcop p

end

end KD
