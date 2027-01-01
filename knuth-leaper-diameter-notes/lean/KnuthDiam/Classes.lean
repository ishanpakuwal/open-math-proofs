import KnuthDiam.Steps
set_option linter.unusedSectionVars false

/-! Gap classes: column `x = ρ + r j`, `ρ = x mod r`. -/

namespace KD

variable {r s : ℕ}

def cls (r : ℕ) {s : ℕ} (u : V r s) : ℕ := X u % r
def jj (r : ℕ) {s : ℕ} (u : V r s) : ℕ := X u / r
/-- largest position in class `ρ`: the gap of class `ρ` has `aa ρ` s-edges. -/
def aa (r s ρ : ℕ) : ℕ := (r + s - 1 - ρ) / r
def AA (r s : ℕ) : ℕ := s / r

section
variable (hr : 1 ≤ r) (hrs : r < s)
include hr

lemma cls_lt (u : V r s) : cls r u < r := Nat.mod_lt _ (by omega)

lemma X_eq (u : V r s) : X u = cls r u + r * jj r u := (Nat.mod_add_div _ _).symm

include hrs

lemma aa_bounds {ρ : ℕ} (hρ : ρ < r) : s ≤ ρ + r * aa r s ρ ∧ ρ + r * aa r s ρ < r + s := by
  unfold aa
  have h1 := Nat.div_mul_le_self (r + s - 1 - ρ) r
  have h2 := Nat.lt_div_mul_add (a := r + s - 1 - ρ) (b := r) (by omega)
  constructor
  · have := Nat.mul_comm r ((r + s - 1 - ρ) / r); omega
  · have := Nat.mul_comm r ((r + s - 1 - ρ) / r); omega

lemma AA_le_aa {ρ : ℕ} (hρ : ρ < r) : AA r s ≤ aa r s ρ := by
  unfold AA aa; exact Nat.div_le_div_right (by omega)

lemma one_le_AA : 1 ≤ AA r s := by
  unfold AA; exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)

lemma rAA : s - r + 1 ≤ r * AA r s ∧ r * AA r s ≤ s := by
  unfold AA
  have h1 := Nat.div_mul_le_self s r
  have h2 := Nat.lt_div_mul_add (a := s) (b := r) (by omega)
  have := Nat.mul_comm r (s / r)
  omega

lemma aa_le_s {ρ : ℕ} (hρ : ρ < r) : aa r s ρ ≤ s := by
  have := aa_bounds hr hrs hρ
  by_contra h
  have : r * s < r * aa r s ρ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  nlinarith

lemma jj_le (u : V r s) : jj r u ≤ aa r s (cls r u) := by
  have hc := cls_lt hr u
  have hx := X_eq hr u
  have hb := aa_bounds hr hrs hc
  have := X_lt u
  by_contra h
  have : r * (aa r s (cls r u) + 1) ≤ r * jj r u := Nat.mul_le_mul_left _ (by omega)
  nlinarith

lemma jj_high (u : V r s) (h : s ≤ X u) : jj r u = aa r s (cls r u) := by
  have hc := cls_lt hr u
  have hx := X_eq hr u
  have hb := aa_bounds hr hrs hc
  have := jj_le hr hrs u
  by_contra h'
  have : r * (jj r u + 1) ≤ r * aa r s (cls r u) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

lemma jj_low (u : V r s) (h : X u < r) : jj r u = 0 := by
  unfold jj; exact Nat.div_eq_of_lt h

lemma cls_low (u : V r s) (h : X u < r) : cls r u = X u := by
  unfold cls; exact Nat.mod_eq_of_lt h

lemma sstep {u v : V r s} (h : X v = X u + r) : cls r v = cls r u ∧ jj r v = jj r u + 1 := by
  unfold cls jj; rw [h]
  exact ⟨Nat.add_mod_right _ _, Nat.add_div_right _ (by omega)⟩

lemma aa_pos {ρ : ℕ} (hρ : ρ < r) : 1 ≤ aa r s ρ :=
  le_trans (one_le_AA hr hrs) (AA_le_aa hr hrs hρ)

end

/-- low end of the gate leaving class `c` at its top. -/
def ff (r s c : ℕ) : ℕ := c + r * aa r s c - s

section
variable (hr : 1 ≤ r) (hrs : r < s)
include hr hrs

lemma ff_lt {c : ℕ} (hc : c < r) : ff r s c < r := by
  have := aa_bounds hr hrs hc; unfold ff; omega

lemma ff_inj {c c' : ℕ} (hc : c < r) (hc' : c' < r) (h : ff r s c = ff r s c') : c = c' := by
  have b1 := aa_bounds hr hrs hc; have b2 := aa_bounds hr hrs hc'
  unfold ff at h
  have e : c + r * aa r s c = c' + r * aa r s c' := by omega
  have := congrArg (· % r) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at this
  exact this

lemma ff_mod {c : ℕ} (hc : c < r) : ff r s c = (c + s * (r - 1)) % r := by
  have b := aa_bounds hr hrs hc
  have hs := aa_le_s hr hrs hc
  have e : c + s * (r - 1) = ff r s c + r * (s - aa r s c) := by
    unfold ff
    zify [show s ≤ c + r * aa r s c by omega, hs, show 1 ≤ r from hr]
    ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ff_lt hr hrs hc)]

/-- a gate step: the top cell of class `c` and the bottom cell of class `ff c`. -/
lemma gate_cls {u v : V r s} (h : X u = X v + s) :
    jj r u = aa r s (cls r u) ∧ jj r v = 0 ∧ cls r v = ff r s (cls r u) := by
  have hu := X_lt u
  have hv : X v < r := by omega
  refine ⟨jj_high hr hrs u (by omega), jj_low hr hrs v hv, ?_⟩
  rw [cls_low hr hrs v hv]
  have := X_eq hr u
  rw [jj_high hr hrs u (by omega)] at this
  unfold ff; omega

end

end KD
