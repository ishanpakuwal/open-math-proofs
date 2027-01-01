import KnuthDiam.Classes
set_option linter.unusedSectionVars false

/-! The odd-gap potential: `Σ θ = AA · K` between gate ends. -/

namespace KD

variable {r s : ℕ}

abbrev isS (u v : V r s) : Prop := X v = X u + r ∨ X u = X v + r

/-- side indicator, constant along a gap. -/
def tv (r s : ℕ) (u : V r s) : ℤ := if (Y u < s ↔ jj r u % 2 = 0) then 1 else -1

def Phi (r s : ℕ) (u : V r s) : ℚ :=
  -(AA r s : ℚ) * (if jj r u % 2 = 1 then (tv r s u : ℚ) else 0) +
  (if aa r s (cls r u) % 2 = 1 then
    (AA r s : ℚ) / aa r s (cls r u) * tv r s u * jj r u else 0)

def theta (r s : ℕ) (u v : V r s) : ℚ :=
  if isS u v ∧ aa r s (cls r u) % 2 = 1 then
    (AA r s : ℚ) / aa r s (cls r u) * tv r s u * di u v else 0

def eps (r s : ℕ) (u v : V r s) : ℤ :=
  if isS u v ∧ aa r s (cls r u) % 2 = 0 then di u v else 0

variable (hr : 1 ≤ r) (hrs : r < s)
include hr hrs

lemma Phi_end (u : V r s) (h : X u < r ∨ s ≤ X u) : Phi r s u = 0 := by
  have hpos := aa_pos hr hrs (cls_lt hr u)
  rcases h with h | h
  · have := jj_low hr hrs u h
    unfold Phi; simp [this]
  · have := jj_high hr hrs u h
    unfold Phi; rw [this]
    have : (aa r s (cls r u) : ℚ) ≠ 0 := by exact_mod_cast (show aa r s (cls r u) ≠ 0 by omega)
    split_ifs <;> first | omega | (field_simp; ring)

lemma tv_sstep {u v : V r s} (h : (G r s hr).Adj u v) (hx : X v = X u + r) :
    tv r s v = tv r s u := by
  have hj := (sstep hr hrs hx).2
  have hy := Y_lt u; have hy' := Y_lt v
  rcases adj_cases hr h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> try omega
  unfold tv; rw [hj]
  rcases h2 with h2 | h2 <;> split_ifs <;> first | rfl | omega

lemma kap_eq {u v : V r s} (hS : isS u v) :
    kap u v = tv r s u * (if jj r u % 2 = 0 then 1 else -1) := by
  unfold kap tv
  rw [if_pos (show X v = X u + r ∨ X u = X v + r from hS)]
  split_ifs <;> first | rfl | omega | norm_num | (exfalso; tauto)

lemma theta_step {u v : V r s} (h : (G r s hr).Adj u v) :
    theta r s u v = (AA r s : ℚ) * kap u v + (Phi r s v - Phi r s u) := by
  have hy := Y_lt u; have hy' := Y_lt v
  rcases adj_cases hr h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- forward s-step
    have hS : isS u v := Or.inl h1
    obtain ⟨hc, hj⟩ := sstep hr hrs h1
    have ht := tv_sstep hr hrs h h1
    have hk := kap_eq hr hrs hS
    have hdi : di u v = 1 := by unfold di; rw [if_pos (Or.inl h1)]
    have hpos := aa_pos hr hrs (cls_lt hr u)
    have hne : (aa r s (cls r u) : ℚ) ≠ 0 := by exact_mod_cast (show aa r s (cls r u) ≠ 0 by omega)
    unfold theta Phi
    rw [hk, hdi, hc, hj, ht]
    simp only [hS, true_and]
    push_cast
    rcases Nat.mod_two_eq_zero_or_one (jj r u) with e | e <;>
    rcases Nat.mod_two_eq_zero_or_one (aa r s (cls r u)) with f | f <;>
    simp [e, f, Nat.add_mod] <;> (try field_simp) <;> ring
  · -- backward s-step
    have hS : isS u v := Or.inr h1
    obtain ⟨hc, hj⟩ := sstep hr hrs (u := v) (v := u) h1
    have ht := tv_sstep hr hrs h.symm h1
    have hk := kap_eq hr hrs hS
    have hdi : di u v = -1 := by unfold di; rw [if_neg (by omega)]
    have hpos := aa_pos hr hrs (cls_lt hr v)
    have hne : (aa r s (cls r v) : ℚ) ≠ 0 := by exact_mod_cast (show aa r s (cls r v) ≠ 0 by omega)
    unfold theta Phi
    rw [hk, hdi, hc, hj, ht]
    simp only [hS, true_and]
    push_cast
    rcases Nat.mod_two_eq_zero_or_one (jj r v) with e | e <;>
    rcases Nat.mod_two_eq_zero_or_one (aa r s (cls r v)) with f | f <;>
    simp [e, f, Nat.add_mod] <;> (try field_simp) <;> ring
  · have hS : ¬ isS u v := by unfold isS; omega
    have hk : kap u v = 0 := by unfold kap; rw [if_neg (show ¬(X v = X u + r ∨ X u = X v + r) from hS)]
    rw [Phi_end hr hrs u (Or.inr (by omega)), Phi_end hr hrs v (Or.inl (by have := X_lt u; omega))]
    unfold theta; simp [hS, hk]
  · have hS : ¬ isS u v := by unfold isS; omega
    have hk : kap u v = 0 := by unfold kap; rw [if_neg (show ¬(X v = X u + r ∨ X u = X v + r) from hS)]
    rw [Phi_end hr hrs v (Or.inr (by omega)), Phi_end hr hrs u (Or.inl (by have := X_lt v; omega))]
    unfold theta; simp [hS, hk]

lemma step_bound (σ : ℚ) (hσ : σ = 1 ∨ σ = -1) {u v : V r s} (h : (G r s hr).Adj u v) :
    |theta r s u v + σ * (eps r s u v : ℚ)| + |((eta u v : ℤ) : ℚ)| ≤ 1 := by
  have hpos := aa_pos hr hrs (cls_lt hr u)
  have hA := AA_le_aa hr hrs (cls_lt hr u)
  have hq : (AA r s : ℚ) / aa r s (cls r u) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (show 0 < aa r s (cls r u) by omega))]; exact_mod_cast hA
  have hq0 : 0 ≤ (AA r s : ℚ) / aa r s (cls r u) := by positivity
  have htv : |(tv r s u : ℚ)| = 1 := by unfold tv; split_ifs <;> simp
  have hdi : |(di u v : ℚ)| = 1 := by unfold di; split_ifs <;> simp
  have hσ' : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  rcases adj_cases hr h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals
    unfold theta eps eta isS
    split_ifs <;> first
      | omega
      | (simp only [abs_mul, Int.cast_zero, mul_zero, add_zero, zero_add, abs_zero, htv, hdi, hσ',
            Int.cast_one, Int.cast_neg, abs_neg, abs_one, abs_of_nonneg hq0]; linarith)
      | (push_cast; simp only [abs_mul, abs_neg, abs_one, htv, hdi, hσ', abs_of_nonneg hq0, abs_zero]; linarith)

end KD
