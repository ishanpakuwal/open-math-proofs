import NB.Final

/-! Proof of (U): d_{−β}(1) > u for 1 < β < 2, by counting. If d_{−β}(1) ≤ u then every
expansion lies in Y; Y has subexponentially many prefixes, but T_{−β} has at least
β^n/2 − 1 cylinders of length n. -/

namespace NB
open Classical

/-! ### Words of Y after their first 1 are φ-images -/

lemma u_123 : u 1 = false ∧ u 2 = false ∧ u 3 = true := by
  have h := phi_eq u
  rw [phi_u, u_zero] at h
  simp only [if_true] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [h]; rfl
  · rw [h]; rfl
  · rw [h]; show phi (sh 1 u) 0 = true; exact phi_zero _

/-- local rule: after a 1 comes 1, or 00 then 1 -/
def Rule (s : Sq) : Prop :=
  ∀ m, s m = true → s (m+1) = true ∨ (s (m+1) = false ∧ s (m+2) = false ∧ s (m+3) = true)

lemma rule_sh {s : Sq} (hs : ALe s u) (h0 : s 0 = true) (h1 : s 1 = false) :
    s 2 = false ∧ s 3 = true := by
  obtain ⟨u1, u2, u3⟩ := u_123
  have hs2 : s 2 = false := by
    by_contra hc
    have hc' : s 2 = true := by simpa using hc
    apply not_alt_of_ale hs
    refine ⟨2, fun i hi => ?_, by rw [u2, hc']; simp, by rw [u2]; simp⟩
    interval_cases i
    · rw [u_zero, h0]
    · rw [u1, h1]
  refine ⟨hs2, ?_⟩
  by_contra hc
  have hc' : s 3 = false := by simpa using hc
  apply not_alt_of_ale hs
  refine ⟨3, fun i hi => ?_, by rw [u3, hc']; simp, by rw [u3]; simp; decide⟩
  interval_cases i
  · rw [u_zero, h0]
  · rw [u1, h1]
  · rw [u2, hs2]

lemma rule_of_InY {w : Sq} (hw : InY w) : Rule w := by
  intro m hm
  cases hm1 : w (m+1)
  · right
    have := rule_sh (hw m).2 (by simpa using hm) (by simpa [Nat.add_comm] using hm1)
    simp only [sh_apply] at this
    rw [Nat.add_comm 2, Nat.add_comm 3] at this
    exact ⟨rfl, this⟩
  · left; rfl

/-- block starts of a sequence obeying the rule -/
def qs (s : Sq) : ℕ → ℕ
  | 0 => 0
  | j + 1 => qs s j + (if s (qs s j + 1) then 1 else 3)

def D (s : Sq) : Sq := fun j => !(s (qs s j + 1))

lemma qs_strict (s : Sq) : StrictMono (qs s) := by
  apply strictMono_nat_of_lt_succ; intro j; simp only [qs]; split_ifs <;> omega

lemma pos_D (s : Sq) (j : ℕ) : pos (D s) j = qs s j := by
  induction j with
  | zero => simp [pos, qs]
  | succ j ih =>
    rw [pos_succ, ih]; simp only [qs, D, L]
    by_cases h : s (qs s j + 1) = true <;> simp [h]

lemma qs_true {s : Sq} (h0 : s 0 = true) (hR : Rule s) (j : ℕ) : s (qs s j) = true := by
  induction j with
  | zero => simpa [qs] using h0
  | succ j ih =>
    simp only [qs]
    rcases hR _ ih with h | ⟨h1, -, h3⟩
    · rw [h]; simpa using h
    · rw [h1]; simpa using h3

lemma phi_D {s : Sq} (h0 : s 0 = true) (hR : Rule s) : phi (D s) = s := by
  funext m
  apply Bool.eq_iff_iff.2
  rw [phi_true_iff]
  simp only [pos_D]
  constructor
  · rintro ⟨j, rfl⟩; exact qs_true h0 hR j
  · intro hm
    have hex : ∃ j, m < qs s (j+1) := ⟨m, lt_of_le_of_lt ((qs_strict s).id_le m)
      ((qs_strict s) (Nat.lt_succ_self m))⟩
    let j := Nat.find hex
    have hj : m < qs s (j+1) := Nat.find_spec hex
    have hj' : qs s j ≤ m := by
      cases hjj : j with
      | zero => simp [qs]
      | succ i =>
        have := Nat.find_min hex (show i < j by omega)
        push Not at this; rw [← hjj] at this ⊢; rw [hjj]; rwa [hjj] at this
    refine ⟨j, ?_⟩
    by_contra hne
    have hlt : qs s j < m := lt_of_le_of_ne hj' hne
    have hq := qs_true h0 hR j
    simp only [qs] at hj
    rcases hR _ hq with h | ⟨h1, h2, -⟩
    · rw [h] at hj; simp at hj; omega
    · rw [h1] at hj; simp at hj
      have : m = qs s j + 1 ∨ m = qs s j + 2 := by omega
      rcases this with e | e
      · rw [e, h1] at hm; exact Bool.noConfusion hm
      · rw [e, h2] at hm; exact Bool.noConfusion hm

/-- preimages of words of Y are in Y -/
lemma InY_of_phi {t : Sq} (h : InY (phi t)) : InY t := by
  intro j
  have hj := h (pos t j)
  rw [sh_phi_pos] at hj
  refine ⟨?_, ?_⟩
  · apply ale_of_not_alt
    intro hlt
    cases htj : t j
    · -- σ^j t = 0 z with z > u
      have e : sh j t = cons false (sh (j+1) t) := by
        rw [eta (sh j t)]; simp [htj, sh_sh, Nat.add_comm]
      rw [e, alt_cons] at hlt
      have h2 := h (pos t (j+1))
      rw [sh_phi_pos] at h2
      have := phi_mono hlt
      rw [phi_u] at this
      exact not_alt_of_ale h2.2 this
    · have e : sh j t 0 = true := by simpa using htj
      exact not_alt_of_ale (Or.inr (alt_zero_of rfl e)) hlt
  · apply ale_of_not_alt
    intro hlt
    have := phi_mono hlt
    rw [phi_u] at this
    exact not_alt_of_ale hj.2 this

lemma desub {w : Sq} (hw : InY w) : w = z0 ∨ ∃ b t, InY t ∧ w = zeros b (phi t) := by
  by_cases hz : ∀ i, w i = false
  · left; funext i; exact hz i
  push Not at hz
  have hex : ∃ i, w i = true := by
    obtain ⟨i, hi⟩ := hz; exact ⟨i, by simpa using hi⟩
  set b := Nat.find hex
  have hb : w b = true := Nat.find_spec hex
  have hlt : ∀ i < b, w i = false := fun i hi => by
    have := Nat.find_min hex hi; simpa using this
  set s := sh b w
  have hs0 : s 0 = true := by simpa [s] using hb
  have hsY : InY s := InY_sh hw b
  have hR := rule_of_InY hsY
  have hphi := phi_D hs0 hR
  right
  refine ⟨b, D s, InY_of_phi (by rw [hphi]; exact hsY), ?_⟩
  rw [hphi]
  funext i
  by_cases hi : i < b
  · rw [hlt i hi, zeros_lt _ _ _ hi]
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + b := ⟨i - b, by omega⟩
    rw [zeros_add]; rfl

end NB
