import TM.Code2

/-! The tent map `T_mu`, its itineraries, and the order lemma. -/

namespace TM

noncomputable def Tmu (mu x : ℝ) : ℝ := 2 * mu * min x (1 - x)

section
variable {mu : ℝ}

lemma Tmu_left {x : ℝ} (h : x ≤ 1 / 2) : Tmu mu x = 2 * mu * x := by
  unfold Tmu; rw [min_eq_left (by linarith)]
lemma Tmu_right {x : ℝ} (h : 1 / 2 ≤ x) : Tmu mu x = 2 * mu * (1 - x) := by
  unfold Tmu; rw [min_eq_right (by linarith)]

lemma Tmu_mem (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ Tmu mu x ∧ Tmu mu x ≤ mu := by
  rcases le_total x (1 / 2) with h | h
  · rw [Tmu_left h]; constructor <;> nlinarith
  · rw [Tmu_right h]; constructor <;> nlinarith

lemma Tmu_it_mem (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    0 ≤ (Tmu mu)^[k] x ∧ (Tmu mu)^[k] x ≤ 1 := by
  induction k with
  | zero => exact ⟨h0, h1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := Tmu_mem hmu0 hmu1 ih.1 ih.2
    exact ⟨this.1, this.2.trans hmu1⟩

noncomputable def itinM (mu x : ℝ) : Wd := fun k => decide (1 / 2 < (Tmu mu)^[k] x)

lemma itinM_sh (x : ℝ) (j : ℕ) : sh (itinM mu x) j = itinM mu ((Tmu mu)^[j] x) := by
  funext n; simp only [sh, itinM, Function.iterate_add_apply]

/-- while two itineraries agree, the difference of the orbits is multiplied by `±2mu`. -/
lemma Tmu_diff {x x' : ℝ} {d : ℕ} (ha : ∀ i < d, itinM mu x i = itinM mu x' i) :
    ∀ j ≤ d, (Tmu mu)^[j] x' - (Tmu mu)^[j] x =
      (2 * mu) ^ j * (if par (itinM mu x) j then -1 else 1) * (x' - x) := by
  intro j hj
  induction j with
  | zero => simp [par]
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', par_succ,
      show ∀ a b : ℝ, Tmu mu a - Tmu mu b = Tmu mu a - Tmu mu b from fun _ _ => rfl]
    have e := ha j (by omega)
    have ih' := ih (by omega)
    by_cases hs : 1 / 2 < (Tmu mu)^[j] x
    · have hs' : 1 / 2 < (Tmu mu)^[j] x' := by
        have : itinM mu x' j = true := by rw [← e]; exact decide_eq_true hs
        simpa [itinM] using this
      have hx : itinM mu x j = true := decide_eq_true hs
      rw [Tmu_right hs.le, Tmu_right hs'.le, hx]
      cases hp : par (itinM mu x) j <;> simp only [hp] at ih' ⊢ <;> simp at ih' ⊢ <;>
        rw [pow_succ] <;>
        first | linear_combination (2*mu) * ih' | linear_combination (-2*mu) * ih'
    · push Not at hs
      have hs' : (Tmu mu)^[j] x' ≤ 1 / 2 := by
        have : itinM mu x' j = false := by rw [← e]; exact decide_eq_false (not_lt.mpr hs)
        simpa [itinM] using this
      have hx : itinM mu x j = false := decide_eq_false (not_lt.mpr hs)
      rw [Tmu_left hs, Tmu_left hs', hx]
      cases hp : par (itinM mu x) j <;> simp only [hp] at ih' ⊢ <;> simp at ih' ⊢ <;>
        rw [pow_succ] <;>
        first | linear_combination (2*mu) * ih' | linear_combination (-2*mu) * ih'

/-- order lemma: `x < x'` forbids `itin x' < itin x` in the tent order -/
lemma itinM_order (hmu : 0 < mu) {x x' : ℝ} (hlt : x < x') : ¬ TLt (itinM mu x') (itinM mu x) := by
  rintro ⟨d, ha, hb, hc⟩
  have hd := Tmu_diff (mu := mu) (x := x) (x' := x') (d := d) (fun i hi => (ha i hi).symm) d le_rfl
  have hpar : par (itinM mu x) d = par (itinM mu x') d := par_congr (fun i hi => (ha i hi).symm)
  have hpos : 0 < (2 * mu) ^ d * (x' - x) := by
    apply mul_pos (by positivity); linarith
  cases hp : par (itinM mu x') d
  · -- even: itin x' d = false, itin x d = true
    have h1 : itinM mu x' d = false := by rw [hc, hp]
    have h2 : itinM mu x d = true := by
      cases h : itinM mu x d
      · exact absurd (h1.trans h.symm) hb
      · rfl
    have a1 : (Tmu mu)^[d] x' ≤ 1 / 2 := by simpa [itinM] using h1
    have a2 : 1 / 2 < (Tmu mu)^[d] x := by simpa [itinM] using h2
    rw [hpar, hp] at hd
    simp only [Bool.false_eq_true, if_false, mul_one] at hd
    linarith
  · have h1 : itinM mu x' d = true := by rw [hc, hp]
    have h2 : itinM mu x d = false := by
      cases h : itinM mu x d
      · rfl
      · exact absurd (h1.trans h.symm) hb
    have a1 : 1 / 2 < (Tmu mu)^[d] x' := by simpa [itinM] using h1
    have a2 : (Tmu mu)^[d] x ≤ 1 / 2 := by simpa [itinM] using h2
    rw [hpar, hp] at hd
    simp only [ite_true] at hd
    nlinarith

lemma lt_of_TLt_itinM (hmu : 0 < mu) {x x' : ℝ} (h : TLt (itinM mu x) (itinM mu x')) : x < x' := by
  rcases lt_trichotomy x x' with c | c | c
  · exact c
  · subst c; exact absurd h (TLt_irrefl _)
  · exact absurd h (itinM_order hmu c)

end

end TM
