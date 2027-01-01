import KnuthDiam.Potential
set_option linter.unusedSectionVars false

/-! Flow conservation through the gaps. -/

namespace KD

variable {r s : ℕ}

def J (r s ρ : ℕ) (u : V r s) : ℤ := if cls r u = ρ then (jj r u : ℤ) else 0
def J' (r s ρ : ℕ) (u : V r s) : ℤ := if cls r u = ρ then (jj r u : ℤ) - aa r s ρ else 0
/-- signed s-steps inside class `ρ`. -/
def Sr (r s ρ : ℕ) (u v : V r s) : ℤ := if isS u v ∧ cls r u = ρ then di u v else 0
/-- signed gate steps whose top cell has class `ρ`. -/
def gH (r s ρ : ℕ) (u v : V r s) : ℤ := if ¬ isS u v ∧ max (X u) (X v) % r = ρ then di u v else 0
/-- signed gate steps whose bottom cell has class `ρ`. -/
def gL (r s ρ : ℕ) (u v : V r s) : ℤ := if ¬ isS u v ∧ min (X u) (X v) % r = ρ then di u v else 0

variable (hr : 1 ≤ r) (hrs : r < s)
include hr hrs

lemma Sr_step_H (ρ : ℕ) {u v : V r s} (h : (G r s hr).Adj u v) :
    Sr r s ρ u v = J r s ρ v - J r s ρ u + aa r s ρ * gH r s ρ u v := by
  rcases adj_cases hr h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · obtain ⟨hc, hj⟩ := sstep hr hrs h1
    unfold Sr J gH di isS; rw [hc, hj]
    split_ifs <;> first | omega | (push_cast; ring)
  · obtain ⟨hc, hj⟩ := sstep hr hrs (u := v) (v := u) h1
    unfold Sr J gH di isS; rw [hc, hj]
    split_ifs <;> first | omega | (push_cast; ring)
  · obtain ⟨ha, hb, -⟩ := gate_cls hr hrs h1
    have hm : max (X u) (X v) = X u := by omega
    unfold Sr J gH di isS; rw [hm, ha, hb]
    change _ = _ - _ + _ * (if ¬ isS u v ∧ cls r _ = ρ then _ else _)
    split_ifs <;> subst_vars <;> first | omega | rfl | (push_cast; ring1) | (rw [show cls r u = cls r v by assumption]; ring1) | simp_all
  · obtain ⟨ha, hb, -⟩ := gate_cls hr hrs h1
    have hm : max (X u) (X v) = X v := by omega
    unfold Sr J gH di isS; rw [hm, ha, hb]
    change _ = _ - _ + _ * (if ¬ isS u v ∧ cls r _ = ρ then _ else _)
    split_ifs <;> subst_vars <;> first | omega | rfl | (push_cast; ring1) | (rw [show cls r u = cls r v by assumption]; ring1) | simp_all

lemma Sr_step_L (ρ : ℕ) {u v : V r s} (h : (G r s hr).Adj u v) :
    Sr r s ρ u v = J' r s ρ v - J' r s ρ u + aa r s ρ * gL r s ρ u v := by
  rcases adj_cases hr h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · obtain ⟨hc, hj⟩ := sstep hr hrs h1
    unfold Sr J' gL di isS; rw [hc, hj]
    split_ifs <;> first | omega | (push_cast; ring)
  · obtain ⟨hc, hj⟩ := sstep hr hrs (u := v) (v := u) h1
    unfold Sr J' gL di isS; rw [hc, hj]
    split_ifs <;> first | omega | (push_cast; ring)
  · obtain ⟨ha, hb, -⟩ := gate_cls hr hrs h1
    have hm : min (X u) (X v) = X v := by omega
    unfold Sr J' gL di isS; rw [hm, ha, hb]
    change _ = _ - _ + _ * (if ¬ isS u v ∧ cls r _ = ρ then _ else _)
    split_ifs <;> subst_vars <;> first | omega | rfl | (push_cast; ring1) | (rw [show cls r u = cls r v by assumption]; ring1) | simp_all
  · obtain ⟨ha, hb, -⟩ := gate_cls hr hrs h1
    have hm : min (X u) (X v) = X u := by omega
    unfold Sr J' gL di isS; rw [hm, ha, hb]
    change _ = _ - _ + _ * (if ¬ isS u v ∧ cls r _ = ρ then _ else _)
    split_ifs <;> subst_vars <;> first | omega | rfl | (push_cast; ring1) | (rw [show cls r u = cls r v by assumption]; ring1) | simp_all

lemma gL_ff {c : ℕ} (hc : c < r) {u v : V r s} (h : (G r s hr).Adj u v) :
    gL r s (ff r s c) u v = gH r s c u v := by
  rcases adj_cases hr h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · unfold gL gH isS; simp [h1]
  · unfold gL gH isS; simp [h1]
  · obtain ⟨-, -, hcl⟩ := gate_cls hr hrs h1
    have hm1 : max (X u) (X v) = X u := by omega
    have hm2 : min (X u) (X v) = X v := by omega
    unfold gL gH; rw [hm1, hm2]
    have e1 : X v % r = cls r v := rfl
    have e2 : X u % r = cls r u := rfl
    rw [e1, e2, hcl]
    have := ff_inj hr hrs (cls_lt hr u) hc
    by_cases hh : cls r u = c
    · simp [hh]
    · have : ff r s (cls r u) ≠ ff r s c := fun e => hh (ff_inj hr hrs (cls_lt hr u) hc e)
      simp [hh, this]
  · obtain ⟨-, -, hcl⟩ := gate_cls hr hrs h1
    have hm1 : max (X u) (X v) = X v := by omega
    have hm2 : min (X u) (X v) = X u := by omega
    unfold gL gH; rw [hm1, hm2]
    have e1 : X v % r = cls r v := rfl
    have e2 : X u % r = cls r u := rfl
    rw [e1, e2, hcl]
    by_cases hh : cls r v = c
    · simp [hh]
    · have : ff r s (cls r v) ≠ ff r s c := fun e => hh (ff_inj hr hrs (cls_lt hr v) hc e)
      simp [hh, this]

lemma dG_sum {u v : V r s} (h : (G r s hr).Adj u v) :
    dG u v = ∑ ρ ∈ Finset.range r, gH r s ρ u v := by
  unfold gH dG isS
  by_cases hS : X v = X u + r ∨ X u = X v + r
  · simp [hS]
  · have hlt : max (X u) (X v) % r ∈ Finset.range r := Finset.mem_range.2 (Nat.mod_lt _ (by omega))
    simp only [hS, not_false_eq_true, true_and, if_false]
    rw [Finset.sum_ite_eq (Finset.range r) (max (X u) (X v) % r)]
    simp [hlt]

lemma eps_sum {u v : V r s} (h : (G r s hr).Adj u v) :
    eps r s u v = ∑ ρ ∈ (Finset.range r).filter (fun ρ => aa r s ρ % 2 = 0), Sr r s ρ u v := by
  unfold eps Sr
  by_cases hS : isS u v
  · simp only [hS, true_and]
    rw [Finset.sum_ite_eq]
    have hlt := cls_lt hr u
    simp [Finset.mem_filter, hlt]
  · simp [hS]

end KD
