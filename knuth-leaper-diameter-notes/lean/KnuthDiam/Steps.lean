import KnuthDiam.Sums

/-! Per-step facts for leaper moves on the `(r+s) × 2s` board. -/

namespace KD

variable {r s : ℕ}

def X (u : V r s) : ℕ := u.1.val
def Y (u : V r s) : ℕ := u.2.val

lemma X_lt (u : V r s) : X u < r + s := u.1.isLt
lemma Y_lt (u : V r s) : Y u < 2 * s := u.2.isLt

lemma adj_cases (hr : 1 ≤ r) {u v : V r s} (h : (G r s hr).Adj u v) :
    (X v = X u + r ∧ (Y v = Y u + s ∨ Y u = Y v + s)) ∨
    (X u = X v + r ∧ (Y v = Y u + s ∨ Y u = Y v + s)) ∨
    (X u = X v + s ∧ (Y v = Y u + r ∨ Y u = Y v + r)) ∨
    (X v = X u + s ∧ (Y v = Y u + r ∨ Y u = Y v + r)) := by
  change LAdj r s u v at h
  unfold LAdj at h
  simp only [Int.natAbs_eq_iff] at h
  unfold X Y
  omega

/-! ### Step functions -/

/-- direction along the column cycle: `+1` for `x ↦ x + r` and `x ↦ x - s`. -/
def di (u v : V r s) : ℤ := if X v = X u + r ∨ X u = X v + s then 1 else -1
/-- up/down count of an `s`-step (`y ↦ y ± s`). -/
def kap (u v : V r s) : ℤ := if X v = X u + r ∨ X u = X v + r then (if Y u < s then 1 else -1) else 0
/-- up/down count of a gate step (`y ↦ y ± r`). -/
def eta (u v : V r s) : ℤ := if X v = X u + r ∨ X u = X v + r then 0 else (if Y u < Y v then 1 else -1)
def dL (u v : V r s) : ℤ := if X v = X u + r ∨ X u = X v + r then di u v else 0
def dG (u v : V r s) : ℤ := if X v = X u + r ∨ X u = X v + r then 0 else di u v

variable (hr : 1 ≤ r) (hrs : r < s)
include hr hrs

lemma step_y {u v : V r s} (h : (G r s hr).Adj u v) :
    (Y v : ℤ) - Y u = s * kap u v + r * eta u v := by
  have hu := Y_lt u; have hv := Y_lt v
  rcases adj_cases hr h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · unfold kap eta; split_ifs <;> omega

lemma step_x {u v : V r s} (h : (G r s hr).Adj u v) :
    (X v : ℤ) - X u = r * dL u v - s * dG u v := by
  rcases adj_cases hr h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · unfold dL dG di; split_ifs <;> first | omega | norm_num

lemma step_psi {u v : V r s} (h : (G r s hr).Adj u v) :
    (2 * r : ℤ) ∣ ((Y v : ℤ) - Y u) + r * di u v - ((s : ℤ) - r) * kap u v := by
  have hu := Y_lt u; have hv := Y_lt v
  rcases adj_cases hr h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · rcases h2 with h2 | h2 <;> unfold di kap <;> split_ifs <;>
    first
    | exact ⟨0, by omega⟩ | exact ⟨1, by omega⟩ | exact ⟨-1, by omega⟩

lemma step_par {u v : V r s} (h : (G r s hr).Adj u v) :
    (2 : ℤ) ∣ kap u v - dL u v := by
  rcases adj_cases hr h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · unfold kap dL di; split_ifs <;>
    first | exact ⟨0, by omega⟩ | exact ⟨1, by omega⟩ | exact ⟨-1, by omega⟩

lemma step_LH {u v : V r s} (h : (G r s hr).Adj u v) :
    |((dL u v : ℤ) : ℚ)| + |((eta u v : ℤ) : ℚ)| ≤ 1 := by
  rcases adj_cases hr h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · unfold dL eta di; split_ifs <;> first | omega | norm_num

lemma step_LG {u v : V r s} (h : (G r s hr).Adj u v) :
    |((dL u v : ℤ) : ℚ)| + |((dG u v : ℤ) : ℚ)| ≤ 1 := by
  rcases adj_cases hr h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · unfold dL dG di; split_ifs <;> first | omega | norm_num

end KD
